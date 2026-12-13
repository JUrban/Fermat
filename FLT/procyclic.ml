(* ========================================================================= *)
(* Procyclic groups, H^1 of a procyclic group and unramified classes (Serre, *)
(* Local Fields, Chap. XIII, section 1, Propositions 1 and 2 and the remark  *)
(* after Proposition 1, pp. 188-189; Serre, Galois Cohomology, II.5.4, p.    *)
(* 94, and II.5.5, Proposition 18, p. 95). The profinite completion of Z is  *)
(* the inverse limit of the Z/n under divisibility (profinite_integer_group, *)
(* with profinite_integer_topology and the generator profinite_integer_one); *)
(* it is an abelian profinite group (PROFINITE_GROUP_PROFINITE_INTEGER). A   *)
(* procyclic presentation of a profinite abelian group G is an element s     *)
(* with compatible continuous homomorphisms p n from G onto Z/n sending s to *)
(* 1, whose kernels form a neighbourhood base of 1 (procyclic_presentation); *)
(* Z-hat has one (PROCYCLIC_PRESENTATION_PROFINITE_INTEGER), and so has any  *)
(* group with a continuous isomorphism onto Z-hat                            *)
(* (PROCYCLIC_PRESENTATION_ISOMORPHISM), such as a quotient G/N isomorphic   *)
(* to Z-hat through a Frobenius element.                                     *)
(* For a discrete torsion G-module M, a continuous crossed homomorphism is   *)
(* determined by its value at s                                              *)
(* (PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISMS_EQ) and every value occurs    *)
(* (PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISM_EXISTS), so c |-> c(s) gives   *)
(* H^1_cont(G,M) = M/(s - 1)M (PROCYCLIC_CONTINUOUS_COHOMOLOGY_1), as in     *)
(* Serre's Proposition 1. The invariants of G are the kernel of s - 1        *)
(* (PROCYCLIC_GROUP_INVARIANTS), so for finite M the group H^1_cont(G,M) is  *)
(* finite with the order of M^G (PROCYCLIC_CONTINUOUS_COHOMOLOGY_1_CARD),    *)
(* which is also the order of H^0_cont(G,M)                                  *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_0). For a profinite G with a closed     *)
(* normal subgroup N, the unramified classes are the image of inflation from *)
(* H^1_cont(G/N,M^N) (group_unramified_cohomology), an r-submodule of        *)
(* H^1_cont(G,M) (SUBMODULE_GROUP_UNRAMIFIED_COHOMOLOGY), onto which         *)
(* inflation is injective by contcohomology.ml's inflation-restriction       *)
(* sequence. As G/N acts on M^N with invariants M^G                          *)
(* (GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS), when G/N has a procyclic    *)
(* presentation and M is finite the unramified classes have the order of M^G *)
(* and of H^0_cont(G,M) (CARD_GROUP_UNRAMIFIED_COHOMOLOGY,                   *)
(* CARD_GROUP_UNRAMIFIED_COHOMOLOGY_0), which is the count used for the      *)
(* local conditions of Selmer groups at primes where M is unramified; for    *)
(* torsion M they form the module M^N/(s - 1)M^N with s a generator of G/N,  *)
(* such as a Frobenius element (GROUP_UNRAMIFIED_COHOMOLOGY_PROCYCLIC). If   *)
(* every open normal quotient of G is cyclic and M is finite with quotients  *)
(* of every order l^k for the primes l dividing |M|, H^2_cont(G,M) is        *)
(* trivial, as in Serre's Proposition 2                                      *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_2_PROCYCLIC): the transition from    *)
(* G/U to a level G/V with |M| dividing [U:V] multiplies the periodicity sum *)
(* by [U:V]. The same holds for M of finite exponent e, with levels for the  *)
(* primes dividing e                                                         *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_2_PROCYCLIC_EXPONENT). For a closed  *)
(* normal N such that the open normal quotients G/U with N <= U are cyclic   *)
(* and have every order l^k for the primes l dividing |M|, and with          *)
(* H^2_cont(N,M) trivial, H^2_cont(G,M) is isomorphic to                     *)
(* H^1_cont(G/N,H^1_cont(N,M))                                               *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_2_HOCHSCHILD_SERRE_PROCYCLIC), the           *)
(* Hochschild-Serre isomorphism used for the local Euler characteristic.     *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 31 theorems of this file are kept.  *)

needs "FLT/contcohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Procyclic presentations. procyclic_presentation G top s p says that G is  *)
(* a profinite abelian group, s is in G, each p n (n nonzero) is a           *)
(* continuous homomorphism onto the discrete Z/n with p n s = 1 rem n, the p *)
(* n are compatible with reduction, and the kernels of the p n form a        *)
(* neighbourhood base of 1. Z-hat with profinite_integer_one and the         *)
(* coordinate maps is one (PROCYCLIC_PRESENTATION_PROFINITE_INTEGER); a      *)
(* continuous isomorphism f from a profinite G onto Z-hat with f s =         *)
(* profinite_integer_one gives one with p n x = f x n                        *)
(* (PROCYCLIC_PRESENTATION_ISOMORPHISM; f is open because G is compact and   *)
(* Z-hat Hausdorff). In a presentation p n (s^k) = k rem n, and every g      *)
(* agrees modulo the kernel of p n with some s^k, 0 < k <= n                 *)
(* (PROCYCLIC_PRESENTATION_POW): the powers of s are dense. Hence on a       *)
(* discrete G-module, an element fixed by s is fixed by G, because its       *)
(* stabilizer is open, and the invariants are the kernel of x |-> s x - x    *)
(* (PROCYCLIC_GROUP_INVARIANTS).                                             *)
(* ------------------------------------------------------------------------- *)

let procyclic_presentation = new_definition
 `procyclic_presentation (G:K group) (top:K topology) s (p:num->K->int) <=>
        profinite_group G top /\ abelian_group G /\ s IN group_carrier G /\
        (!n. ~(n = 0)
             ==> group_homomorphism (G,integer_mod_group n) (p n) /\
                 continuous_map
                  (top,discrete_topology(group_carrier(integer_mod_group n)))
                  (p n) /\
                 p n s = &1 rem &n) /\
        (!m n x. ~(m = 0) /\ ~(n = 0) /\ m divides n /\ x IN group_carrier G
                 ==> p n x rem &m = p m x) /\
        (!w. open_in top w /\ group_id G IN w
             ==> ?n. ~(n = 0) /\
                     !x. x IN group_carrier G /\ p n x = &0 ==> x IN w)`;;

let PROCYCLIC_PRESENTATION_POW = prove
 (`!G (top:K topology) s p n.
        procyclic_presentation G top s p /\ ~(n = 0)
        ==> (!k. p n (group_pow G s k) = &k rem &n) /\
            !g. g IN group_carrier G
                ==> ?k. 0 < k /\ k <= n /\ p n (group_pow G s k) = p n g /\
                        p n (group_mul G (group_inv G g) (group_pow G s k)) =
                        &0`,
  REWRITE_TAC[procyclic_presentation] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "continuous_map")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. (p:num->K->int) n (group_pow G s k) = &k rem &n`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`s:K`; `k:num`] (MATCH_MP GROUP_HOMOMORPHISM_POW (ASSUME
     `group_homomorphism (G,integer_mod_group n) ((p:num->K->int) n)`))) THEN
    ASM_REWRITE_TAC[GROUP_POW_INTEGER_MOD_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_MUL_RID];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (p:num->K->int) n g /\ p n g < &n` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (G,integer_mod_group n) ((p:num->K->int) n)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `g:K` o CONJUNCT1) THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = if (p:num->K->int) n g = &0 then n else num_of_int(p n g)` THEN
  SUBGOAL_THEN `0 < k /\ k <= n /\ &k rem &n = (p:num->K->int) n g`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_REM_REFL] THEN
    ASM_SIMP_TAC[LE_1; LE_REFL] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE; INT_OF_NUM_OF_INT;
                 INT_REM_EQ_SELF] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
   `group_homomorphism (G,integer_mod_group n) ((p:num->K->int) n)`)) THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
   `group_homomorphism (G,integer_mod_group n) ((p:num->K->int) n)`)) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_POW; INTEGER_MOD_GROUP] THEN
  REPEAT DISCH_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_ADD_LINV; INT_REM_ZERO]);;

let PROCYCLIC_GROUP_INVARIANTS = prove
 (`!r G (top:K topology) s p (M:B group#(A->B->B)) (act:K->B->B).
        procyclic_presentation G top s p /\
        discrete_group_module r G top M act
        ==> group_invariants G M act =
            group_kernel (FST M,FST M)
             (\x. group_mul (FST M) (act s x) (group_inv (FST M) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [procyclic_presentation]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_invariants; group_kernel; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[GSYM group_div] THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN
  EQ_TAC THENL [DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `group_stabilizer G (act:K->B->B) x subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `group_stabilizer G (act:K->B->B) x` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p:num->K->int`)) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "open_in"))
          (concl th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID];
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC)] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `s:K`; `p:num->K->int`;
                 `N:num`] PROCYCLIC_PRESENTATION_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:K` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_pow G s k IN group_stabilizer G (act:K->B->B) x /\
    group_mul G (group_inv G g) (group_pow G s k) IN
    group_stabilizer G act x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_POW THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[group_stabilizer; IN_ELIM_THM]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:K) IN group_stabilizer G (act:K->B->B) x` MP_TAC THENL
   [SUBGOAL_THEN
     `(g:K) = group_mul G (group_pow G s k)
               (group_inv G (group_mul G (group_inv G g) (group_pow G s k)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_POW; GROUP_INV;
                   GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[group_stabilizer; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* H^1 of a procyclic group (Serre, Local Fields, Chap. XIII, section 1,     *)
(* Proposition 1 and the remark after it, p. 189). Let M be a discrete       *)
(* torsion G-module. A continuous crossed homomorphism is constant near each *)
(* point, so two that agree at s agree on the dense powers of s and hence    *)
(* everywhere (PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISMS_EQ). Conversely,   *)
(* for m in M choose N with the kernel of p N fixing m; the partial norm T   *)
(* of m of length N (groupcohomology.ml's group_partial_norm) is fixed by s, *)
(* and if T has order k then the partial norms of m are periodic modulo k N, *)
(* so c(g) = N_i(m) for p (k N) g = i rem k N is a continuous crossed        *)
(* homomorphism with c(s) = m                                                *)
(* (PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISM_EXISTS). With                  *)
(* contcohomology.ml's GROUP_CONTINUOUS_COHOMOLOGY_1 this makes c |-> c(s)   *)
(* an isomorphism of r-modules H^1_cont(G,M) = M/(s - 1)M                    *)
(* (PROCYCLIC_CONTINUOUS_COHOMOLOGY_1): the principal crossed homomorphisms  *)
(* are those with c(s) in (s - 1)M. For finite M, the kernel and image of s  *)
(* - 1 give |M| = |M^G| |(s - 1)M|, so H^1_cont(G,M) is finite of order      *)
(* |M^G| (PROCYCLIC_CONTINUOUS_COHOMOLOGY_1_CARD), which is the order of     *)
(* H^0_cont(G,M) for any finite discrete module                              *)
(* (CARD_GROUP_CONTINUOUS_COHOMOLOGY_0).                                     *)
(* ------------------------------------------------------------------------- *)

let PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISMS_EQ = prove
 (`!G (top:K topology) s p (M:B group#(A->B->B)) (act:K->B->B) r c c'.
        procyclic_presentation G top s p /\ group_module r G M act /\
        c IN continuous_crossed_homomorphisms G top M act /\
        c' IN continuous_crossed_homomorphisms G top M act /\
        c s = c' s
        ==> c = c'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [procyclic_presentation]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  UNDISCH_TAC `c IN continuous_crossed_homomorphisms G (top:K topology)
                 (M:B group#(A->B->B)) (act:K->B->B)` THEN
  UNDISCH_TAC `c' IN continuous_crossed_homomorphisms G (top:K topology)
                 (M:B group#(A->B->B)) (act:K->B->B)` THEN
  ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "lc'")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "lc")) THEN
  SUBGOAL_THEN
   `!k. (c:K->B) (group_pow G s (SUC k)) = c' (group_pow G s (SUC k))`
  (LABEL_TAC "pow") THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[GSYM ONE; GROUP_POW_1]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[group_pow] THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:K` THEN
  ASM_CASES_TAC `(g:K) IN group_carrier G` THENL
   [ALL_TAC;
    MAP_EVERY UNDISCH_TAC
     [`(c:K->B) IN EXTENSIONAL (group_carrier G)`;
      `(c':K->B) IN EXTENSIONAL (group_carrier G)`] THEN
    REWRITE_TAC[IN_EXTENSIONAL] THEN
    DISCH_THEN(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "lc" (MP_TAC o SPEC `g:K`) THEN
  REMOVE_THEN "lc'" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':K->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(v INTER v':K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!u v v':K->bool. v SUBSET u ==> v INTER v' SUBSET u`) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    ASM_SIMP_TAC[OPEN_IN_SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `left_coset G (group_inv G g) (v INTER v':K->bool)` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "open_in"))
          (concl th) &&
      not(can (find_term ((=) `c:K->B`)) (concl th)) &&
      not(can (find_term ((=) `c':K->B`)) (concl th)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; GROUP_INV;
                 OPEN_IN_INTER] THEN
    ASM_SIMP_TAC[IN_LEFT_COSET; GROUP_INV; GROUP_ID; GROUP_INV_INV;
                 GROUP_MUL_RID; IN_INTER];
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `s:K`; `p:num->K->int`;
                 `n:num`] PROCYCLIC_PRESENTATION_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:K` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_pow G s k IN (v INTER v':K->bool)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `group_mul G (group_inv G g) (group_pow G s k):K`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; IN_LEFT_COSET;
                 GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `k = SUC(k - 1)` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(c:K->B) (group_pow G s (SUC(k - 1)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `v:K->bool`)) (concl th) &&
      can (find_term ((=) `c:K->B`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pow" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `v':K->bool`)) (concl th) &&
      can (find_term ((=) `c':K->B`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

let PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISM_EXISTS = prove
 (`!r G (top:K topology) s p (M:B group#(A->B->B)) (act:K->B->B) m.
        procyclic_presentation G top s p /\
        discrete_group_module r G top M act /\
        (!x. x IN group_carrier(FST M)
             ==> ?k. ~(k = 0) /\ group_pow (FST M) x k = group_id(FST M)) /\
        m IN group_carrier(FST M)
        ==> ?c. c IN continuous_crossed_homomorphisms G top M act /\ c s = m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [procyclic_presentation]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`; `m:B`] GROUP_PARTIAL_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `group_stabilizer G (act:K->B->B) m` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p:num->K->int`)) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "open_in"))
          (concl th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID];
    REWRITE_TAC[group_stabilizer; IN_ELIM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?k. ~(k = 0) /\
        group_pow (FST M)
         (group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s N m) k =
        group_id(FST(M:B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(k * N = 0) /\ 0 < k * N` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `~(k * N = 0)`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                     fst(dest_const t) = "group_homomorphism"))
          (concl th))) THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `s:K`; `p:num->K->int`;
                 `N:num`] PROCYCLIC_PRESENTATION_POW) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_REM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `s:K`; `p:num->K->int`;
                 `k * N:num`] PROCYCLIC_PRESENTATION_POW) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_REM; MULT_EQ_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x j. x IN group_carrier G /\ (p:num->K->int) N x = &0
          ==> (act:K->B->B) x
               (group_partial_norm G (M:B group#(A->B->B)) act s j m) =
              group_partial_norm G M act s j m`
  (LABEL_TAC "fix") THENL
   [REWRITE_TAC[GSYM RIGHT_IMP_FORALL_THM] THEN
    X_GEN_TAC `x:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier G ==> (act:K->B->B) x (act y m) = act y m`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G x y) m` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G y x) m` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `abelian_group(G:K group)` THEN
        REWRITE_TAC[abelian_group] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `s:K`; `m:B`] GROUP_PARTIAL_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s
          (i MOD (k * N)) m =
        group_partial_norm G M act s i m`
  (LABEL_TAC "permod") THENL
   [SUBGOAL_THEN
     `!i. group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s (N + i) m =
          group_mul (FST M) (group_partial_norm G M act s N m)
                            (group_partial_norm G M act s i m)`
    (LABEL_TAC "per1") THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `s:K`; `m:B`] GROUP_PARTIAL_NORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
      AP_TERM_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW; MOD_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a i. group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s
              (a * N + i) m =
            group_mul (FST M)
             (group_pow (FST M) (group_partial_norm G M act s N m) a)
             (group_partial_norm G M act s i m)`
    (LABEL_TAC "pera") THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; group_pow] THEN
        ASM_SIMP_TAC[GROUP_MUL_LID];
        GEN_TAC THEN
        REWRITE_TAC[ARITH_RULE `SUC a * N + i = N + a * N + i`] THEN
        USE_THEN "per1" (fun th -> REWRITE_TAC[th]) THEN
        POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[group_pow; GROUP_POW; GROUP_MUL_ASSOC]];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN
    USE_THEN "pera"
     (MP_TAC o SPECL [`k * (i DIV (k * N))`; `i MOD (k * N)`]) THEN
    SUBGOAL_THEN `(k * (i DIV (k * N))) * N + i MOD (k * N) = i`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`i:num`; `k * N:num`] DIVISION) THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:K. g IN group_carrier G
          ==> ?i. (p:num->K->int) (k * N) g = &(i MOD (k * N))`
  (LABEL_TAC "cidx") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    EXISTS_TAC `num_of_int((p:num->K->int) (k * N) (g:K))` THEN
    SUBGOAL_THEN `p (k * N) (g:K) IN group_carrier(integer_mod_group(k * N))`
    MP_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,integer_mod_group (k * N))
                                      ((p:num->K->int) (k * N))` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; MOD_LT; GSYM INT_OF_NUM_LT];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = RESTRICTION (group_carrier G)
         (\g:K. group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s
                  (num_of_int((p:num->K->int) (k * N) g)) m)` THEN
  SUBGOAL_THEN
   `!g i. g IN group_carrier G /\
          (p:num->K->int) (k * N) g = &(i MOD (k * N))
          ==> (c:K->B) g =
              group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s i m`
  (LABEL_TAC "cchar") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[RESTRICTION] THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g i j. g IN group_carrier G /\
            (p:num->K->int) (k * N) g = &(i MOD (k * N))
            ==> (act:K->B->B) g
                 (group_partial_norm G (M:B group#(A->B->B)) act s j m) =
                act (group_pow G s i) (group_partial_norm G M act s j m)`
  (LABEL_TAC "fixg") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?u. u IN group_carrier G /\ (p:num->K->int) N u = &0 /\
          g = group_mul G (group_pow G s i) u`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `group_mul G (group_inv G (group_pow G s i)) (g:K)` THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_MUL_ASSOC;
                   GROUP_MUL_RINV; GROUP_MUL_LID] THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`N:num`; `k * N:num`;
        `group_mul G (group_inv G (group_pow G s i)) (g:K)`] o
       check (fun th -> can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "num_divides")) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; MULT_EQ_0; DIVIDES_LMUL;
                   DIVIDES_REFL] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism (G,integer_mod_group (k * N))
                           ((p:num->K->int) (k * N))`)) THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism (G,integer_mod_group (k * N))
                           ((p:num->K->int) (k * N))`)) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_POW; INTEGER_MOD_GROUP] THEN
      REPEAT DISCH_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
      REWRITE_TAC[INT_ADD_LINV; INT_REM_ZERO];
      ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  EXISTS_TAC `c:K->B` THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:K->B`]
                IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "cidx" (X_CHOOSE_TAC `i:num` o
      C MATCH_MP (ASSUME `(g:K) IN group_carrier G`)) THEN
    SUBGOAL_THEN
     `(c:K->B) g =
      group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s i m`
    SUBST1_TAC THENL
     [USE_THEN "cchar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
    USE_THEN "cidx" (X_CHOOSE_TAC `i:num` o
      C MATCH_MP (ASSUME `(g:K) IN group_carrier G`)) THEN
    USE_THEN "cidx" (X_CHOOSE_TAC `j:num` o
      C MATCH_MP (ASSUME `(h:K) IN group_carrier G`)) THEN
    SUBGOAL_THEN
     `(c:K->B) g =
      group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s i m`
    SUBST1_TAC THENL
     [USE_THEN "cchar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:K->B) h =
      group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s j m`
    SUBST1_TAC THENL
     [USE_THEN "cchar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:K->B) (group_mul G g h) =
      group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s (i + j) m`
    SUBST1_TAC THENL
     [USE_THEN "cchar" MATCH_MP_TAC THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
       `group_homomorphism (G,integer_mod_group (k * N))
                           ((p:num->K->int) (k * N))`)) THEN
      ASM_SIMP_TAC[GROUP_MUL; INTEGER_MOD_GROUP] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM; MOD_ADD_MOD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `s:K`; `m:B`] GROUP_PARTIAL_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "fixg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{h | h IN topspace top /\
           (p:num->K->int) (k * N) h IN {p (k * N) (g:K)}}` THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `continuous_map
         (top,discrete_topology (group_carrier (integer_mod_group (k * N))))
         ((p:num->K->int) (k * N))` THEN
      REWRITE_TAC[continuous_map; OPEN_IN_DISCRETE_TOPOLOGY;
                  TOPSPACE_DISCRETE_TOPOLOGY] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[SING_SUBSET] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1
        (GEN_REWRITE_RULE I [topological_group] th)]) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1
        (GEN_REWRITE_RULE I [topological_group] th)]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING];
      FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1
        (GEN_REWRITE_RULE I [topological_group] th)]) THEN
      X_GEN_TAC `h:K` THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      STRIP_TAC THEN
      USE_THEN "cidx" (X_CHOOSE_TAC `i:num` o
        C MATCH_MP (ASSUME `(g:K) IN group_carrier G`)) THEN
      TRANS_TAC EQ_TRANS
       `group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s i m` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      USE_THEN "cchar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `(c:K->B) s =
      group_partial_norm G (M:B group#(A->B->B)) (act:K->B->B) s 1 m`
    SUBST1_TAC THENL
     [USE_THEN "cchar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_OF_NUM_REM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `s:K`; `m:B`] GROUP_PARTIAL_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[num_CONV `1`; group_pow; GROUP_MUL_LID]]);;

let PROCYCLIC_CONTINUOUS_COHOMOLOGY_1 = prove
 (`!r G (top:K topology) s p (M:B group#(A->B->B)) (act:K->B->B).
        procyclic_presentation G top s p /\
        discrete_group_module r G top M act /\
        (!x. x IN group_carrier(FST M)
             ==> ?k. ~(k = 0) /\ group_pow (FST M) x k = group_id(FST M))
        ==> isomorphic_module r
             (group_continuous_cohomology G top M act 1,
              quotient_module M
               (group_image (FST M,FST M)
                 (\x. group_mul (FST M) (act s x) (group_inv (FST M) x))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [procyclic_presentation]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`]
                MODULE_HOMOMORPHISM_GROUP_MODULE_DIFFERENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`;
                 `\x. group_mul (FST(M:B group#(A->B->B)))
                       ((act:K->B->B) s x) (group_inv (FST M) x)`]
                SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  ABBREV_TAC
   `S = group_image (FST M,FST M)
         (\x. group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) s x)
                        (group_inv (FST M) x))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `S:B->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  SUBGOAL_THEN `S normal_subgroup_of FST(M:B group#(A->B->B))` ASSUME_TAC
  THENL [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_crossed_homomorphisms G (top:K topology)
      (M:B group#(A->B->B)) (act:K->B->B) subgroup_of
    FST(product_module (group_carrier G) (\g:K. M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
      `SND(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
      `continuous_crossed_homomorphisms G (top:K topology)
         (M:B group#(A->B->B)) (act:K->B->B)`]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN continuous_crossed_homomorphisms G (top:K topology)
               (M:B group#(A->B->B)) (act:K->B->B)
        ==> c s IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`]
                GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] ISOMORPHIC_MODULE_TRANS) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated
      (FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B)))))
      (continuous_crossed_homomorphisms G (top:K topology) M (act:K->B->B))`;
    `SND(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
    `FST(quotient_module (M:B group#(A->B->B)) S)`;
    `SND(quotient_module (M:B group#(A->B->B)) S)`;
    `\c:K->B. right_coset (FST(M:B group#(A->B->B))) S (c s)`]
   FIRST_MODULE_EPIMORPHISM_THEOREM) THEN
  REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN
   `group_kernel
     (subgroup_generated
       (FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B)))))
       (continuous_crossed_homomorphisms G (top:K topology) M (act:K->B->B)),
      FST(quotient_module M S))
     (\c:K->B. right_coset (FST M) S (c s)) =
    principal_crossed_homomorphisms G M act`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_kernel; QUOTIENT_MODULE_ALT; QUOTIENT_GROUP;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `c:K->B` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(c:K->B) s IN S` MP_TAC THENL
       [MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `S:B->bool`; `(c:K->B) s`]
                      RIGHT_COSET_EQ_SUBGROUP) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `right_coset (FST(M:B group#(A->B->B))) S ((c:K->B) s) = S` THEN
      DISCH_THEN(K ALL_TAC) THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`G:K group`; `top:K topology`; `s:K`;
                           `p:num->K->int`; `M:B group#(A->B->B)`;
                           `act:K->B->B`; `r:A ring`]
                          PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISMS_EQ) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act:K->B->B`]
                    PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
      ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(c:K->B) IN continuous_crossed_homomorphisms G (top:K topology)
                      (M:B group#(A->B->B)) (act:K->B->B)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                       `M:B group#(A->B->B)`; `act:K->B->B`]
                      PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
        ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `S:B->bool`; `(c:K->B) s`]
                    RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      EXPAND_TAC "S" THEN
      REWRITE_TAC[group_image; IN_IMAGE; RESTRICTION] THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
      `SND(product_module (group_carrier G) (\g:K. (M:B group#(A->B->B))))`;
      `continuous_crossed_homomorphisms G (top:K topology)
         (M:B group#(A->B->B)) (act:K->B->B)`]
     MODULE_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_PRODUCT_MODULE;
                 SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS];
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
    REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\c:K->B. right_coset (FST(M:B group#(A->B->B))) S (c s)) =
        right_coset (FST M) S o (\c. c s)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        MP_TAC(ISPECL [`r:A ring`; `group_carrier G:K->bool`;
                       `\g:K. (M:B group#(A->B->B))`; `s:K`]
                      MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`; `S:B->bool`]
                      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
        ASM_REWRITE_TAC[PAIR] THEN
        SIMP_TAC[MODULE_EPIMORPHISM_GEN]];
      ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   QUOTIENT_MODULE_ALT; QUOTIENT_GROUP] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:B->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `c:K->B`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        EXISTS_TAC `(c:K->B) s` THEN ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:B`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `s:K`;
                       `p:num->K->int`; `M:B group#(A->B->B)`;
                       `act:K->B->B`; `x:B`]
                      PROCYCLIC_CONTINUOUS_CROSSED_HOMOMORPHISM_EXISTS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:K->B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `c:K->B` THEN ASM_REWRITE_TAC[]]]]);;

let PROCYCLIC_CONTINUOUS_COHOMOLOGY_1_CARD = prove
 (`!r G (top:K topology) s p (M:B group#(A->B->B)) (act:K->B->B).
        procyclic_presentation G top s p /\
        discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 1))) /\
            CARD(group_carrier
                  (FST(group_continuous_cohomology G top M act 1))) =
            CARD(group_invariants G M act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [procyclic_presentation]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `s:K`;
                 `p:num->K->int`; `M:B group#(A->B->B)`; `act:K->B->B`]
                PROCYCLIC_CONTINUOUS_COHOMOLOGY_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `x:B`]
                  FINITE_GROUP_ELEMENT_ORDER_NONZERO) THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `x:B`]
                  GROUP_ELEMENT_ORDER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `s:K`;
                 `p:num->K->int`; `M:B group#(A->B->B)`; `act:K->B->B`]
                PROCYCLIC_GROUP_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`]
                MODULE_HOMOMORPHISM_GROUP_MODULE_DIFFERENCE) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `\x. group_mul (FST(M:B group#(A->B->B)))
                       ((act:K->B->B) s x) (group_inv (FST M) x)`]
                CARD_GROUP_KERNEL_IMAGE) THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `\x. group_mul (FST(M:B group#(A->B->B)))
                       ((act:K->B->B) s x) (group_inv (FST M) x)`]
                SUBGROUP_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = group_image (FST M,FST M)
         (\x. group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) s x)
                        (group_inv (FST M) x))` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `S normal_subgroup_of FST(M:B group#(A->B->B))` ASSUME_TAC
  THENL [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN; MODULE_ISOMORPHISM_GEN] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((num->K)->B)->bool)->(B->bool)`
    (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(quotient_module (M:B group#(A->B->B)) S)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_MODULE_ALT; QUOTIENT_GROUP; SIMPLE_IMAGE;
                 FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(group_continuous_cohomology G (top:K topology)
                       (M:B group#(A->B->B)) (act:K->B->B) 1)) =_c
    group_carrier(FST(quotient_module M S))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
    REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC `f:(((num->K)->B)->bool)->(B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[CARD_FINITE_CONG]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `CARD(group_carrier(FST(quotient_module (M:B group#(A->B->B)) S)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_MODULE_ALT; QUOTIENT_GROUP] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `S:B->bool`]
                LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(CARD(S:B->bool) = 0)` ASSUME_TAC THENL
   [SUBGOAL_THEN `FINITE(S:B->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; subgroup_of]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id(FST(M:B group#(A->B->B)))` THEN
    ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
   `!a b c n:num. a * c = n /\ b * c = n /\ ~(c = 0) ==> a = b`) THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(S:B->bool)`; `CARD(group_carrier(FST(M:B group#(A->B->B))))`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* H^2 of a procyclic group (Serre, Local Fields, Chap. XIII, section 1,     *)
(* Proposition 2, p. 189; Serre, Galois Cohomology, I.3.2). Let every open   *)
(* normal quotient G/U of a profinite G be cyclic, and let M be a finite     *)
(* discrete G-module such that, for each prime l dividing |M| and every k,   *)
(* some open normal quotient has order l^k (true for Z-hat, and for the tame *)
(* inertia quotient when |M| is prime to the residue characteristic). The    *)
(* order of a quotient G/U divides that of G/V for V <= U                    *)
(* (CARD_QUOTIENT_GROUP_DIVIDES_SUBSET), so these levels give, below any     *)
(* open normal U, an open normal V with |G/U||M| dividing |G/V|              *)
(* (PROFINITE_GROUP_LEVEL_MULTIPLE, through PRIMEPOW_DIVISORS_DIVIDES). For  *)
(* a 2-cochain z on G/U, the periodicity sum of its transition to G/V, taken *)
(* with a generator of G/V, is the periodicity sum of z with the image       *)
(* generator (GROUP_PERIODICITY_SUM_TRANSITION), and over d periods it is    *)
(* the d-th power of the sum over one period                                 *)
(* (GROUP_PERIODICITY_SUM_MULTIPLE). Here d = [U:V] is a multiple of |M|, so *)
(* the power is trivial and the transition is a coboundary                   *)
(* (GROUP_COCYCLES_2_CYCLIC_COBOUNDARY). By the limit theorem every class of *)
(* H^2_cont(G,M) comes from some G/U, so H^2_cont(G,M) is trivial            *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_2_PROCYCLIC). The same proof works   *)
(* for a discrete M of finite exponent e, that is x^e = 1 for all x in M,    *)
(* with levels for the primes dividing e                                     *)
(* (TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_2_PROCYCLIC_EXPONENT).               *)
(* ------------------------------------------------------------------------- *)

let CARD_QUOTIENT_GROUP_DIVIDES_SUBSET = prove
 (`!G U V:K->bool.
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U /\
        FINITE(group_carrier(quotient_group G V))
        ==> CARD(group_carrier(quotient_group G U)) divides
            CARD(group_carrier(quotient_group G V))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CARD_DIVIDES_GROUP_EPIMORPHIC_IMAGE THEN
  EXISTS_TAC `\X. right_coset G U (@g:K. g IN X)` THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `Y:K->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `right_coset G V (x:K)` THEN ASM_SIMP_TAC[] THEN
  EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[]);;

let PROFINITE_GROUP_LEVEL_MULTIPLE = prove
 (`!G (top:K topology) U m.
        profinite_group G top /\ U normal_subgroup_of G /\ open_in top U /\
        ~(m = 0) /\
        (!l k. prime l /\ l divides m
               ==> ?W. W normal_subgroup_of G /\ open_in top W /\
                       CARD(group_carrier(quotient_group G W)) = l EXP k)
        ==> ?V. V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
                CARD(group_carrier(quotient_group G U)) * m divides
                CARD(group_carrier(quotient_group G V))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(CARD(group_carrier(quotient_group G (U:K->bool))) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `top:K topology`; `U:K->bool`]
      PROFINITE_GROUP_FINITE_QUOTIENT) THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC `N = CARD(group_carrier(quotient_group G (U:K->bool)))` THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    GEN `l:num` o SPECL [`l:num`; `N * m:num`]) THEN
  DISCH_THEN(X_CHOOSE_TAC `W:num->K->bool`) THEN
  ABBREV_TAC `P = {l | prime l /\ l divides m}` THEN
  SUBGOAL_THEN `FINITE(P:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..m` THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
    ASM_MESON_TAC[DIVIDES_LE; LE_0];
    ALL_TAC] THEN
  ABBREV_TAC `V = INTERS ((U:K->bool) INSERT IMAGE W (P:num->bool))` THEN
  SUBGOAL_THEN
   `!X. X IN (U:K->bool) INSERT IMAGE W (P:num->bool)
        ==> X normal_subgroup_of G /\ open_in top X`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(V:K->bool) normal_subgroup_of G /\ open_in top V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_OF_INTERS;
      MATCH_MP_TAC OPEN_IN_INTERS] THEN
    ASM_SIMP_TAC[NOT_INSERT_EMPTY; FINITE_INSERT; FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `V:K->bool`]
    PROFINITE_GROUP_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!X. X IN (U:K->bool) INSERT IMAGE W (P:num->bool)
        ==> CARD(group_carrier(quotient_group G X)) divides
            CARD(group_carrier(quotient_group G V))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_QUOTIENT_GROUP_DIVIDES_SUBSET THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "V" THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `V:K->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "V" THEN SET_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[PRIMEPOW_DIVISORS_DIVIDES] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:num) divides m` THENL
   [TRANS_TAC DIVIDES_TRANS `CARD(group_carrier(quotient_group G
                               ((W:num->K->bool) p)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(p:num) IN P` ASSUME_TAC THENL
       [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
        can (find_term ((=) `W:num->K->bool`)) (concl th) &&
        is_forall(concl th) && not(can (find_term ((=) `P:num->bool`))
                                    (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
      MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE o check (fun th ->
        concl th = `(p:num) EXP k divides N * m`)) THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN
      MATCH_MP_TAC(ARITH_RULE `k < p EXP k ==> p EXP k <= n ==> k <= n`) THEN
      TRANS_TAC LTE_TRANS `2 EXP k` THEN REWRITE_TAC[LT_POW2_REFL] THEN
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_SIMP_TAC[PRIME_GE_2];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `p:num` THEN EXPAND_TAC "P" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    TRANS_TAC DIVIDES_TRANS `N:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `m:num` THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      EXPAND_TAC "N" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT]]]);;

let GROUP_PERIODICITY_SUM_MULTIPLE = prove
 (`!r (G:K group) (M:B group#(A->B->B)) s (c:(num->K)->B) n d.
        module r M /\ s IN group_carrier G /\
        c IN group_carrier(FST(group_cochains G M 2)) /\
        group_pow G s n = group_id G
        ==> group_periodicity_sum G M s (d * n) c =
            group_pow (FST M) (group_periodicity_sum G M s n c) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`d:num`,`d:num`) THEN
  INDUCT_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `s:K`;
                   `c:(num->K)->B`] GROUP_PERIODICITY_SUM) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; group_pow];
    REWRITE_TAC[MULT_CLAUSES; group_pow] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `s:K`;
                   `c:(num->K)->B`; `n:num`; `d * n:num`]
      GROUP_PERIODICITY_SUM_ADD_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let GROUP_PERIODICITY_SUM_TRANSITION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V w z k.
        group_module r G M act /\
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U /\
        w IN group_carrier(quotient_group G V) /\
        z IN group_carrier(FST(group_cochains (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),SND M) 2))
        ==> group_periodicity_sum (quotient_group G V)
              (subgroup_generated (FST M)
                (group_invariants (subgroup_generated G V) M act),SND M)
              w k
              (group_compatible_cochain_map (quotient_group G V) 2
                 (\X. right_coset G U (@g. g IN X)) (\x:B. x) z) =
            group_periodicity_sum (quotient_group G U)
              (subgroup_generated (FST M)
                (group_invariants (subgroup_generated G U) M act),SND M)
              (right_coset G U (@g. g IN w)) k z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `w' = right_coset G U (@g:K. g IN w)` THEN
  SUBGOAL_THEN `(w':K->bool) IN group_carrier(quotient_group G U)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w'" THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; BETA_THM] o
      CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h subgroup_of G
        ==> group_invariants (subgroup_generated G h) (M:B group#(A->B->B))
              (act:K->B->B) subgroup_of FST M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`;
                   `group_invariants (subgroup_generated G (h:K->bool))
                      (M:B group#(A->B->B)) (act:K->B->B)`]
      SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `V:K->bool`; `U:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_MONO) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(M:B group#(A->B->B))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (z:(num->K->bool)->B)
          (\j:num. if j = 0 then group_pow (quotient_group G U) w' i
                   else w') IN
        group_invariants (subgroup_generated G (U:K->bool))
          (M:B group#(A->B->B)) (act:K->B->B)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `z:(num->K->bool)->B`)) (concl th) &&
      not(is_forall(concl th)) && not(is_eq(concl th)))) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (ISPECL [`r:A ring`;
      `quotient_group G (U:K->bool)`] IN_GROUP_COCHAINS) th]) THEN
    DISCH_THEN(MP_TAC o SPEC
     `\j:num. if j = 0 then group_pow (quotient_group G (U:K->bool)) w' i
              else (w':K->bool)` o
     CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_POW];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   NORMAL_SUBGROUP_IMP_SUBGROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[group_periodicity_sum] THEN
  SUBGOAL_THEN
   `!i. group_compatible_cochain_map (quotient_group G V) 2
          (\X. right_coset G U (@g:K. g IN X)) (\x:B. x) z
          (\j:num. if j = 0 then group_pow (quotient_group G V) w i else w) =
        (z:(num->K->bool)->B)
          (\j:num. if j = 0 then group_pow (quotient_group G U) w' i
                   else w')`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `i:num` THEN
    REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
    SUBGOAL_THEN
     `(\j:num. if j = 0 then group_pow (quotient_group G V) w i else w) IN
      group_tuples (quotient_group G (V:K->bool)) 2`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[o_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "w'" THEN
    MP_TAC(ISPECL [`quotient_group G (V:K->bool)`;
                   `quotient_group G (U:K->bool)`;
                   `\X. right_coset G U (@g:K. g IN X)`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`w:K->bool`; `i:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h subgroup_of FST(M:B group#(A->B->B)) /\
        (!i. (z:(num->K->bool)->B)
               (\j:num. if j = 0 then group_pow (quotient_group G U) w' i
                        else w') IN h)
        ==> group_sum (subgroup_generated (FST M) h) {i | i < k}
              (\i. z(\j:num. if j = 0 then group_pow (quotient_group G U) w' i
                             else w')) =
            group_sum (FST M) {i | i < k}
              (\i. z(\j:num. if j = 0 then group_pow (quotient_group G U) w' i
                             else w'))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated (FST(M:B group#(A->B->B))) h`;
                   `FST(M:B group#(A->B->B))`; `\x:B. x`; `{i:num | i < k}`;
                   `\i. (z:(num->K->bool)->B)
                          (\j:num. if j = 0
                                   then group_pow (quotient_group G U) w' i
                                   else w')`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
                 FINITE_RESTRICT; FINITE_NUMSEG_LT;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[o_DEF; ETA_AX];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) {i | i < k}
      (\i. (z:(num->K->bool)->B)
             (\j:num. if j = 0 then group_pow (quotient_group G U) w' i
                      else w'))` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "group_sum"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN ASM SET_TAC[]);;

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_2_PROCYCLIC = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        (!U. U normal_subgroup_of G /\ open_in top U
             ==> cyclic_group(quotient_group G U)) /\
        FINITE(group_carrier(FST M)) /\
        (!l k. prime l /\ l divides CARD(group_carrier(FST M))
               ==> ?U. U normal_subgroup_of G /\ open_in top U /\
                       CARD(group_carrier(quotient_group G U)) = l EXP k)
        ==> trivial_group(FST(group_continuous_cohomology G top M act 2))`,
  let mentions s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
    check (head "group_module" o concl)) THEN
  REWRITE_TAC[trivial_group] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_SING] THEN X_GEN_TAC `x:((num->K)->B)->bool` THEN
  EQ_TAC THENL [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN
                REWRITE_TAC[GROUP_ID]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `2`;
                 `x:((num->K)->B)->bool`]
    GROUP_CONTINUOUS_INFLATION_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:K->bool`
   (X_CHOOSE_THEN `y:((num->K->bool)->B)->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `x:((num->K)->B)->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(U:K->bool) normal_subgroup_of G`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    head "IN" (concl th) &&
    lhand(concl th) = `y:((num->K->bool)->B)->bool`)) THEN
  REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY (ASSUME
   `group_module r (quotient_group G (U:K->bool))
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G U) M (act:K->B->B)),SND M)
      (group_quotient_action act)`)] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K->bool)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `U:K->bool`;
                 `CARD(group_carrier(FST(M:B group#(A->B->B))))`]
    PROFINITE_GROUP_LEVEL_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN MESON_TAC[GROUP_ID];
    DISCH_THEN(X_CHOOSE_THEN `V:K->bool` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(MP_TAC o SPEC `V:K->bool` o check (fun th ->
    is_forall(concl th) && mentions "cyclic_group" (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[cyclic_group]] THEN
  DISCH_THEN(X_CHOOSE_THEN `sv:K->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `U:K->bool`]
    PROFINITE_GROUP_FINITE_QUOTIENT) THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`; `V:K->bool`]
    PROFINITE_GROUP_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    GROUP_QUOTIENT_TRANSITION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:(num->K->bool)->B) IN
    group_carrier(FST(group_cochains (quotient_group G U)
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G U) M (act:K->B->B)),SND M) 2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(num->K->bool)->B) IN group_cocycles (quotient_group G U)
        (subgroup_generated (FST(M:B group#(A->B->B)))
          (group_invariants (subgroup_generated G U) M (act:K->B->B)),SND M)
        (group_quotient_action act) 2` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:((num->K->bool)->B)->bool`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                 `V:K->bool`; `2`]
    GROUP_CONTINUOUS_INFLATION_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th o check
   (fun th -> head "IN" (concl th) &&
              mentions "group_cohomology" (concl th) &&
              can (find_term ((=) `z:(num->K->bool)->B`)) (concl th)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`; `2`]
    GROUP_INFLATION_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(num->K->bool)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `z' = group_compatible_cochain_map (quotient_group G V) 2
           (\X. right_coset G (U:K->bool) (@g. g IN X)) (\x:B. x)
           (z:(num->K->bool)->B)` THEN
  SUBGOAL_THEN
   `(z':(num->K->bool)->B) IN
    group_cocycles (quotient_group G V)
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)
      (group_quotient_action act) 2`
  ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `quotient_group G (V:K->bool)`;
      `quotient_group G (U:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (U:K->bool)) M
           (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (V:K->bool)) M
           (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`;
      `\X. right_coset G (U:K->bool) (@g. g IN X)`; `\x:B. x`; `2`;
      `z:(num->K->bool)->B`] GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `q:num` o GEN_REWRITE_RULE I [divides] o
    check (fun th -> head "num_divides" (concl th) &&
                     mentions "quotient_group" (concl th))) THEN
  ABBREV_TAC `N = CARD(group_carrier(quotient_group G (U:K->bool)))` THEN
  ABBREV_TAC `m = CARD(group_carrier(FST(M:B group#(A->B->B))))` THEN
  ABBREV_TAC `su = right_coset G (U:K->bool) (@g:K. g IN sv)` THEN
  SUBGOAL_THEN `(su:K->bool) IN group_carrier(quotient_group G U)`
  ASSUME_TAC THENL
   [EXPAND_TAC "su" THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; BETA_THM] o
      CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
        head "group_homomorphism" (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_periodicity_sum (quotient_group G V)
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M) sv
      (CARD(group_carrier(quotient_group G V))) z' =
    group_id(FST M)`
  ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`; `V:K->bool`; `sv:K->bool`;
                   `z:(num->K->bool)->B`;
                   `CARD(group_carrier(quotient_group G (V:K->bool)))`]
      GROUP_PERIODICITY_SUM_TRANSITION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `(n * m) * q = (q * m) * n:num`] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_group G (U:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (U:K->bool)) M
           (act:K->B->B)),SND M)`;
      `su:K->bool`; `z:(num->K->bool)->B`; `N:num`; `q * m:num`]
      GROUP_PERIODICITY_SUM_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
          check (fun th -> concl th =
            `group_module r (quotient_group G (U:K->bool))
               (subgroup_generated (FST(M:B group#(A->B->B)))
                 (group_invariants (subgroup_generated G U) M (act:K->B->B)),
                SND M)
               (group_quotient_action act)`));
        EXPAND_TAC "N" THEN MATCH_MP_TAC GROUP_POW_GROUP_ORDER THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(N * m) * q = (q * m) * N:num` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group G (U:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (U:K->bool)) M
           (act:K->B->B)),SND M)`;
      `su:K->bool`; `z:(num->K->bool)->B`; `N:num`; `q * m:num`]
      GROUP_PERIODICITY_SUM_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
        check (fun th -> concl th =
          `group_module r (quotient_group G (U:K->bool))
             (subgroup_generated (FST(M:B group#(A->B->B)))
               (group_invariants (subgroup_generated G U) M (act:K->B->B)),
              SND M)
             (group_quotient_action act)`));
      EXPAND_TAC "N" THEN MATCH_MP_TAC GROUP_POW_GROUP_ORDER THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
   `group_periodicity_sum (quotient_group G U)
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G (U:K->bool)) M
          (act:K->B->B)),SND M) su N z IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `quotient_group G (U:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (U:K->bool)) M
           (act:K->B->B)),SND M)`; `su:K->bool`; `z:(num->K->bool)->B`]
      GROUP_PERIODICITY_SUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
        check (fun th -> concl th =
          `group_module r (quotient_group G (U:K->bool))
             (subgroup_generated (FST(M:B group#(A->B->B)))
               (group_invariants (subgroup_generated G U) M (act:K->B->B)),
              SND M)
             (group_quotient_action act)`));
      DISCH_THEN(MP_TAC o SPEC `N:num` o CONJUNCT1) THEN
      REWRITE_TAC[FST] THEN
      MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
        `group_invariants (subgroup_generated G (U:K->bool))
           (M:B group#(A->B->B)) (act:K->B->B)`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FST; GROUP_POW_SUBGROUP_GENERATED] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL] THEN
  EXPAND_TAC "m" THEN ASM_SIMP_TAC[GROUP_POW_GROUP_ORDER; GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z':(num->K->bool)->B) IN
    group_coboundaries (quotient_group G V)
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)
      (group_quotient_action act) 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `quotient_group G (V:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (V:K->bool)) M
           (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`; `sv:K->bool`;
      `z':(num->K->bool)->B`] GROUP_COCYCLES_2_CYCLIC_COBOUNDARY) THEN
    ASM_REWRITE_TAC[group_image; IN_IMAGE] THEN
    EXISTS_TAC `group_id(FST(M:B group#(A->B->B)))` THEN
    REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED; GROUP_ID] THEN
    MP_TAC(ISPECL [`r:A ring`; `quotient_group G (V:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (V:K->bool)) M
           (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`] GROUP_MODULE_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    SIMP_TAC[group_homomorphism; FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPEC `subgroup_generated (FST(M:B group#(A->B->B)))
                  (group_invariants (subgroup_generated G (V:K->bool)) M
                    (act:K->B->B))` GROUP_ID) THEN
  SIMP_TAC[CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group G (V:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (V:K->bool)) M
           (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`; `2`; `z':(num->K->bool)->B`]
    GROUP_COHOMOLOGY_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`; `2`]
    GROUP_CONTINUOUS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  SIMP_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Unramified classes (Serre, Galois Cohomology, II.5.5, Proposition 18,     *)
(* p. 95, and II.5.4, p. 94). For a profinite G and a closed normal subgroup *)
(* N (an inertia group), group_unramified_cohomology G top N M act is the    *)
(* image of contcohomology.ml's inflation H^1_cont(G/N,M^N) ->               *)
(* H^1_cont(G,M), with the quotient topology on G/N. It is an r-submodule    *)
(* (SUBMODULE_GROUP_UNRAMIFIED_COHOMOLOGY), and inflation is injective onto  *)
(* it (GROUP_CONTINUOUS_INFLATION_RESTRICTION_CLOSED). The invariants of G/N *)
(* acting on M^N are M^G (GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS). So if *)
(* G/N has a procyclic presentation, for instance from an isomorphism with   *)
(* Z-hat (PROCYCLIC_PRESENTATION_ISOMORPHISM), and M is finite, the          *)
(* unramified classes have the order of M^G                                  *)
(* (CARD_GROUP_UNRAMIFIED_COHOMOLOGY), that is of H^0_cont(G,M)              *)
(* (CARD_GROUP_UNRAMIFIED_COHOMOLOGY_0). M need not be unramified: the       *)
(* classes are those inflated from M^N. A module monomorphism is an          *)
(* isomorphism onto its image (MODULE_ISOMORPHISM_ONTO_IMAGE, the module     *)
(* form of grouptheory.ml's GROUP_ISOMORPHISM_ONTO_IMAGE), so for discrete   *)
(* torsion M the unramified classes, as an r-submodule of H^1_cont(G,M), are *)
(* isomorphic to H^1_cont(G/N,M^N), that is to M^N/(s - 1)M^N, where s acts  *)
(* through group_quotient_action (GROUP_UNRAMIFIED_COHOMOLOGY_PROCYCLIC).    *)
(* ------------------------------------------------------------------------- *)

let group_unramified_cohomology = new_definition
 `group_unramified_cohomology (G:K group) (top:K topology) N
                              (M:B group#(A->B->B)) (act:K->B->B) =
        group_image
         (FST(group_continuous_cohomology (quotient_group G N)
               (quotient_topology (top,right_coset G N))
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G N) M act),SND M)
               (group_quotient_action act) 1),
          FST(group_continuous_cohomology G top M act 1))
         (group_continuous_inflation G top N M act 1)`;;

let SUBMODULE_GROUP_UNRAMIFIED_COHOMOLOGY = prove
 (`!r G (top:K topology) N (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        N normal_subgroup_of G /\ closed_in top N
        ==> submodule r (group_continuous_cohomology G top M act 1)
                        (group_unramified_cohomology G top N M act)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_unramified_cohomology] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`]
                GROUP_CONTINUOUS_INFLATION_RESTRICTION_CLOSED) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT1) THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(group_continuous_cohomology (quotient_group G (N:K->bool))
          (quotient_topology (top,right_coset G N))
          (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G N) M (act:K->B->B)),
           SND M)
          (group_quotient_action act) 1)`;
    `SND(group_continuous_cohomology (quotient_group G (N:K->bool))
          (quotient_topology (top,right_coset G N))
          (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G N) M (act:K->B->B)),
           SND M)
          (group_quotient_action act) 1)`;
    `FST(group_continuous_cohomology G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) 1)`;
    `SND(group_continuous_cohomology G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) 1)`;
    `group_continuous_inflation G (top:K topology) (N:K->bool)
       (M:B group#(A->B->B)) (act:K->B->B) 1`]
   SUBMODULE_GROUP_IMAGE)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_QUOTIENT_GROUP;
               DISCRETE_GROUP_MODULE_QUOTIENT_TOPOLOGY]);;

(* The class of a continuous 1-cocycle z restricts to the trivial class on a *)
(* closed subgroup N iff z agrees on N with a coboundary g |-> g m - m       *)
(* (GROUP_CONTINUOUS_RESTRICTION_1_TRIVIAL), so the unramified classes are   *)
(* the classes of the continuous 1-cocycles vanishing on N                   *)
(* (GROUP_UNRAMIFIED_COHOMOLOGY_1_CLASSES).                                  *)
let GROUP_CONTINUOUS_RESTRICTION_1_TRIVIAL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) N z.
        profinite_group G top /\ discrete_group_module r G top M act /\
        N subgroup_of G /\ closed_in top N /\
        z IN group_continuous_cocycles G top M act 1
        ==> (group_continuous_restriction G top N M act 1
               (right_coset
                 (subgroup_generated (FST(group_cochains G M 1))
                    (group_continuous_cocycles G top M act 1))
                 (group_continuous_coboundaries G top M act 1) z) =
             group_id(FST(group_continuous_cohomology (subgroup_generated G N)
                            (subtopology top N) M act 1)) <=>
             ?m. m IN group_carrier(FST M) /\
                 !g. g IN N
                     ==> z(\i:num. g) =
                         group_mul (FST M) (act g m) (group_inv (FST M) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_continuous_restriction] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `profinite_group (subgroup_generated G (N:K->bool)) (subtopology top N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_CLOSED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top (N:K->bool),top) (\x:K. x) /\
    group_homomorphism (subgroup_generated G N,G) (\x:K. x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; CONTINUOUS_MAP_ID;
             GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (subgroup_generated G (N:K->bool))
      (subtopology top N) (M:B group#(A->B->B)) (act:K->B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `subgroup_generated G (N:K->bool)`;
                   `subtopology (top:K topology) N`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `\x:K. x`]
      DISCRETE_GROUP_MODULE_PULLBACK) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `subgroup_generated G (N:K->bool)`;
                 `subtopology (top:K topology) N`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `act:K->B->B`; `\x:K. x`; `z:(num->K)->B`]
    GROUP_CONTINUOUS_RESTRICTION_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `zn = group_compatible_cochain_map (subgroup_generated G N) 1
                     (\x:K. x) (\x:B. x) (z:(num->K)->B)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology (top:K topology) N`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1:num`] GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC
     (MP_TAC o SPEC `zn:(num->K)->B`))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `subtopology (top:K topology) N`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_CONTINUOUS_COBOUNDARIES_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `zn:(num->K)->B`]
    GROUP_COBOUNDARIES_1) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module] o
      check (fun th -> can (find_term ((=) `subtopology (top:K topology) N`))
                           (concl th) &&
                       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "discrete_group_module"))
                           (concl th)));
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(zn:(num->K)->B) IN
    group_carrier(FST(group_cochains (subgroup_generated G (N:K->bool))
                       (M:B group#(A->B->B)) 1))`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC
     `(zn:(num->K)->B) IN
      group_continuous_cocycles (subgroup_generated G (N:K->bool))
        (subtopology (top:K topology) N) (M:B group#(A->B->B))
        (act:K->B->B) 1` THEN
    SIMP_TAC[group_continuous_cocycles; group_continuous_cochains; IN_INTER;
             IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICTION_EXTENSION] THEN
  SUBGOAL_THEN
   `!g:K. g IN N
          ==> RESTRICTION (group_carrier G)
                (\g. (z:(num->K)->B) (\i:num. g)) g = z(\i. g)`
  (fun th -> SIMP_TAC[th]) THENL
   [REWRITE_TAC[RESTRICTION] THEN ASM_SMT_TAC[subgroup_of; SUBSET];
    MESON_TAC[]]);;

let GROUP_UNRAMIFIED_COHOMOLOGY_1_CLASSES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) N.
    profinite_group G top /\ discrete_group_module r G top M act /\
    N normal_subgroup_of G /\ closed_in top N
    ==> group_unramified_cohomology G top N M act =
        {right_coset
           (subgroup_generated (FST(group_cochains G M 1))
              (group_continuous_cocycles G top M act 1))
           (group_continuous_coboundaries G top M act 1) z |z|
         z IN group_continuous_cocycles G top M act 1 /\
         !t. t IN group_tuples G 1 /\ t 0 IN N ==> z t = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`]
                GROUP_CONTINUOUS_INFLATION_RESTRICTION_CLOSED) THEN
  ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM group_unramified_cohomology] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[group_kernel] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1:num`]
    CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:((num->K)->B)->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `z:(num->K)->B` THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`;
                   `z:(num->K)->B`] GROUP_CONTINUOUS_RESTRICTION_1_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier G) (\g. (z:(num->K)->B)(\i:num. g)) IN
      continuous_crossed_homomorphisms G (top:K topology)
        (M:B group#(A->B->B)) (act:K->B->B) /\
      RESTRICTION (group_carrier G)
        (\g. group_mul (FST M) ((act:K->B->B) g m)
               (group_inv (FST(M:B group#(A->B->B))) m)) IN
      continuous_crossed_homomorphisms G top M act /\
      RESTRICTION (group_carrier G)
        (\g. group_mul (FST M) ((act:K->B->B) g m)
               (group_inv (FST(M:B group#(A->B->B))) m)) IN
      principal_crossed_homomorphisms G M act`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`]
        GROUP_CONTINUOUS_COCYCLES_1) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!s t x:K->B. s SUBSET t /\ x IN s ==> x IN t /\ x IN s`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
        EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
      ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
    EXISTS_TAC
     `RESTRICTION (group_tuples G 1)
        (\t:num->K. group_mul
           (FST(product_module (group_carrier G)
                  (\g:K. (M:B group#(A->B->B)))))
           (group_inv
              (FST(product_module (group_carrier G) (\g:K. M)))
              (RESTRICTION (group_carrier G)
                 (\g. group_mul (FST M) ((act:K->B->B) g m)
                        (group_inv (FST M) m))))
           (RESTRICTION (group_carrier G) (\g. (z:(num->K)->B)(\i:num. g)))
           (t 0))` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
     `group_mul
        (FST(product_module (group_carrier G)
               (\g:K. (M:B group#(A->B->B)))))
        (group_inv (FST(product_module (group_carrier G) (\g:K. M)))
           (RESTRICTION (group_carrier G)
              (\g. group_mul (FST M) ((act:K->B->B) g m)
                     (group_inv (FST M) m))))
        (RESTRICTION (group_carrier G) (\g. (z:(num->K)->B)(\i:num. g)))`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of];
                    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:num->K` THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION; product_module; PRODUCT_GROUP; FST] THEN
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
      `M:B group#(A->B->B)`; `act:K->B->B`; `z:(num->K)->B`; rand(rand w)]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(fun (asl,w) ->
      let tm = lhand w in
      let y = rand(lhand(rand tm)) in
      SUBGOAL_THEN (mk_eq(tm,y)) SUBST1_TAC THENL
       [MATCH_MP_TAC(GROUP_RULE
         `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                    ==> group_div G x (group_mul G (group_inv G y) x) = y`)
        THEN ASM_SMT_TAC[subgroup_of; SUBSET];
        ASM_REWRITE_TAC[]]);
    DISCH_THEN(X_CHOOSE_THEN `z:(num->K)->B`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    CONJ_TAC THENL [EXISTS_TAC `z:(num->K)->B` THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`;
                   `z:(num->K)->B`] GROUP_CONTINUOUS_RESTRICTION_1_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `group_id(FST(M:B group#(A->B->B)))` THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_GROUP_TUPLES]]);;

let CARD_GROUP_UNRAMIFIED_COHOMOLOGY = prove
 (`!r G (top:K topology) N s p (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        N normal_subgroup_of G /\ closed_in top N /\
        procyclic_presentation (quotient_group G N)
         (quotient_topology (top,right_coset G N)) s p /\
        FINITE(group_carrier(FST M))
        ==> CARD(group_unramified_cohomology G top N M act) =
            CARD(group_invariants G M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `N:K->bool`]
                GROUP_CONTINUOUS_INFLATION_RESTRICTION_CLOSED) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (N:K->bool)`;
    `quotient_topology (top:K topology,right_coset G N)`; `s:K->bool`;
    `p:num->(K->bool)->int`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`]
   PROCYCLIC_CONTINUOUS_COHOMOLOGY_1_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_QUOTIENT_TOPOLOGY] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`]
                GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_unramified_cohomology; group_image] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]);;

let FINITE_GROUP_UNRAMIFIED_COHOMOLOGY = prove
 (`!r G (top:K topology) N s p (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        N normal_subgroup_of G /\ closed_in top N /\
        procyclic_presentation (quotient_group G N)
         (quotient_topology (top,right_coset G N)) s p /\
        FINITE(group_carrier(FST M))
        ==> FINITE(group_unramified_cohomology G top N M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (N:K->bool)`;
    `quotient_topology (top:K topology,right_coset G N)`; `s:K->bool`;
    `p:num->(K->bool)->int`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`]
   PROCYCLIC_CONTINUOUS_COHOMOLOGY_1_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_QUOTIENT_TOPOLOGY] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[group_unramified_cohomology; group_image; FINITE_IMAGE]);;

let CARD_GROUP_UNRAMIFIED_COHOMOLOGY_0 = prove
 (`!r G (top:K topology) N s p (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act /\
        N normal_subgroup_of G /\ closed_in top N /\
        procyclic_presentation (quotient_group G N)
         (quotient_topology (top,right_coset G N)) s p /\
        FINITE(group_carrier(FST M))
        ==> CARD(group_unramified_cohomology G top N M act) =
            CARD(group_carrier
                  (FST(group_continuous_cohomology G top M act 0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `N:K->bool`;
                 `s:K->bool`; `p:num->(K->bool)->int`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] CARD_GROUP_UNRAMIFIED_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_GROUP_CONTINUOUS_COHOMOLOGY_0 THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[discrete_group_module]);;
