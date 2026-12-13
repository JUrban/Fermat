(* ========================================================================= *)
(* The Greenberg-Wiles formula over Q from Poitou-Tate. The predicate        *)
(* poitou_tate_gw_q is used only as a hypothesis of theorems. Its data are G *)
(* = G_{Q,S} with local groups Gv v and maps iv v into G, the place vp of p  *)
(* and the real place vinf in S, a discrete k[G]-module M with its Tate dual *)
(* Ms, and local conditions L v in H^1(Gv v,M) and Ls v in H^1(Gv v,Ms). It  *)
(* asserts                                                                   *)
(* (D0) finiteness of H^0, H^1 and H^2, (D1) exactness of the seven-term     *)
(* Poitou-Tate sequence from H^1_L(G,M) to H^0(G,Ms)^dual -> 0 for some      *)
(* k-linear maps, (D2) Tate's global Euler characteristic and (D3) the local *)
(* one at the finite places of S (Washington in Cornell-Silverman-Stevens,   *)
(* Propositions 10, 11 and 3, pp. 119-120 and 108; Neukirch-Schmidt-Wingberg *)
(* (8.6.10), (8.7.4) and (7.3.1)). Only dimensions are used, so the maps of  *)
(* (D1) are existential and no pairing occurs; Ls v is a parameter, intended *)
(* to be the annihilator of L v. Its eventual proof is local and global      *)
(* duality.                                                                  *)
(*                                                                           *)
(* The Greenberg-Wiles formula (GREENBERG_WILES_FORMULA_Q; Washington,       *)
(* Theorem 2, p. 111) is the alternating dimension count along the sequence  *)
(* (MODULE_EXACTNESS_DIMENSION_SEVEN) combined with (D2) and (D3); the real  *)
(* place, a finite group of order prime to char k, has H^1 = H^2 = 0         *)
(* (MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_FINITE_UNIT, the only lemma *)
(* taken from adjointzero.ml).                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "Library/isum.ml";;
needs "FLT/adjointzero.ml";;

(* ------------------------------------------------------------------------- *)
(* Selmer sets. For module homomorphisms res v from X and submodules L v,    *)
(* the x with res v x in L v for all v in S form a submodule                 *)
(* (SUBMODULE_SELMER_SET), and they are the kernel of the map into the       *)
(* product of the quotients by the L v (GROUP_KERNEL_RESTRICTION_QUOTIENT).  *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_SELMER_SET = prove
 (`!r (X:B group#(A->B->B)) (Y:W->C group#(A->C->C)) (res:W->B->C) L S.
        module r X /\
        (!v. v IN S
             ==> module r (Y v) /\ module_homomorphism r (X,Y v) (res v) /\
                 submodule r (Y v) (L v))
        ==> submodule r X
              {x | x IN group_carrier(FST X) /\
                   !v. v IN S ==> res v x IN L v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST X) /\ !v. v IN S ==> res v x IN L v} =
    INTERS (group_carrier(FST(X:B group#(A->B->B))) INSERT
            {{x | x IN group_carrier(FST X) /\ (res:W->B->C) v x IN L v} |
             v IN S})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_INSERT; IN_INTER; INTERS_GSPEC;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBMODULE_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(X:B group#(A->B->B))`;
                   `SND(X:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `v:W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(X:B group#(A->B->B))`;
                   `SND(X:B group#(A->B->B))`;
                   `FST((Y:W->C group#(A->C->C)) v)`;
                   `SND((Y:W->C group#(A->C->C)) v)`;
                   `(res:W->B->C) v`; `(L:W->C->bool) v`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[PAIR]]);;
