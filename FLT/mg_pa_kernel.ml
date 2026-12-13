(* ========================================================================= *)
(* Points in the kernel of reduction of a finite flat group scheme over      *)
(* Z_(p), p odd, and their displacements by inertia; the kernel of reduction *)
(* on the p-power torsion of J_0(N) for p not dividing N.                    *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, (v,m) a place of k over   *)
(* an odd prime p, D and I the decomposition group and the inertia group of  *)
(* the place, and s a finite flat cocommutative Hopf algebra over Z_(p)      *)
(* whose points in k are killed by a power of p. If N is a subgroup of the   *)
(* points that D maps to itself and q is a point congruent to the counit     *)
(* modulo m such that t q - q lies in N for every t in I, then q lies in N   *)
(* (HOPF_POINTS_PLACE_INERTIA_QUOTIENT_TRIVIAL). The same holds in every     *)
(* finite power of a group M that s models (a group isomorphism f from the   *)
(* points onto M that carries the Galois action to an action act on M), for  *)
(* the tuples whose components are images of points congruent to the counit  *)
(* (FLAT_MODEL_PLACE_INERTIA_QUOTIENT_TRIVIAL). For J_0(N), p odd not        *)
(* dividing N, and a reduction map red of the full torsion model: a tuple x  *)
(* of points of J_0(N)[p^n] with red (x i) = 0 for all i, whose inertia      *)
(* displacements lie in a subgroup that D maps to itself, lies in that       *)
(* subgroup (MG_PA_KERNEL_INERTIA). The statement is false at p = 2 (a point *)
(* of order 2 in the kernel of reduction of an ordinary curve, the trivial   *)
(* subgroup).                                                                *)
(*                                                                           *)
(* How the proofs go. (1) Pure group theory: if "q in K, t q - q in N for    *)
(* all t in J ==> q in N" holds in a group G for the subgroups N of a        *)
(* subgroup K that a set D of endomorphisms maps to itself, it holds in      *)
(* every finite power of G for the powers of K                               *)
(* (PRODUCT_GROUP_DISPLACEMENT_SUBGROUP): by induction on the index set,     *)
(* first for the projection of N to the old coordinates, then for the        *)
(* elements of N that are trivial there                                      *)
(* (GROUP_DISPLACEMENT_SUBGROUP_EXTENSION). No tensor power of the Hopf      *)
(* algebra is needed. (2) The comparison with the completion: an embedding   *)
(* of k into an algebraic closure c of Q_p over the place, the base change   *)
(* of s to Z_p, and an isomorphism of the points of the base change in c     *)
(* with the points of s in k that is equivariant through                     *)
(* local_galois_to_global and carries "congruent to the counit modulo m" to  *)
(* "congruent to the counit modulo the open unit ball"                       *)
(* (HOPF_PLACE_PADIC_MODEL; the congruence is checked on the generators inl  *)
(* x, inr z of the tensor ring, RING_HOMOMORPHISMS_CONGRUENT_SUBRING). (3)   *)
(* The statement for one Hopf algebra over Z_p is                            *)
(* HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL of FLT/flatordinary.ml,        *)
(* where p is odd; the bridge between the inertia elements is                *)
(* LOCAL_GALOIS_TO_GLOBAL_INERTIA_PLACE of FLT/ml_p_flatconn.ml.             *)
(*                                                                           *)
(* MG_PA_KERNEL_INERTIA rests on the full torsion model MG_ACL_FULL_MODEL of *)
(* FLT/mg_acl_joins.ml. No new constant. The file pins the numeral           *)
(* priorities after its needs lines and restores the interface at its end.   *)
(* ========================================================================= *)

let mg_pa_kernel_saved_tie = !type_invention_error;;
(* The needs lines: FLT/mg_pa_defs.ml (the definition of                     *)
(* jzero_reduction_modl) with the files of J_0(N), FLT/mg_acl_joins.ml       *)
(* (the full torsion model), FLT/localfield_topology.ml and FLT/             *)
(* ml_p_flatconn.ml (the chain of the flat Galois modules: flatcases.ml,     *)
(* flatordinary.ml, flatordline.ml, flatrep_padic.ml, localfield_l2g.ml).    *)
type_invention_error := false;;
needs "FLT/mg_acl_joins.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_p_flatconn.ml";;
type_invention_error := true;;

let mg_pa_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The conjuncts of a theorem as assumptions with the given labels.          *)

let mg_pa_kernel_labels (labs:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c) (zip labs (CONJUNCTS th));;

(* ========================================================================= *)
(* Groups.                                                                   *)
(* ========================================================================= *)

(* The restriction of tuples to a smaller index set is a homomorphism.       *)

let GROUP_HOMOMORPHISM_PRODUCT_RESTRICTION = prove
 (`!(G:X->A group) s t.
        s SUBSET t
        ==> group_homomorphism (product_group t G,product_group s G)
                               (RESTRICTION s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `i:X` THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `\x:X->A. x i` THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_PRODUCT_PROJECTION THEN
  UNDISCH_TAC `(i:X) IN s` THEN UNDISCH_TAC `(s:X->bool) SUBSET t` THEN
  SET_TAC[]);;

(* Two identities in a group.                                                *)

let GROUP_DIV_MUL_INV_SHUFFLE = prove
 (`!G (a:A) b x y.
        a IN group_carrier G /\ b IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_div G (group_mul G (group_inv G a) b)
                        (group_mul G (group_inv G y) x) =
            group_mul G (group_inv G a) (group_mul G (group_div G b x) y)`,
  GROUP_TAC);;

let GROUP_MUL_INV_MUL_CANCEL = prove
 (`!G (x:A) y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G y (group_mul G (group_inv G y) x) = x`,
  GROUP_TAC);;

(* The step of the induction below, for abstract groups. A group P1 with a   *)
(* homomorphism pmap onto a group P0 and a homomorphism imap from a group G, *)
(* a subgroup C1 of P1 such that two elements of C1 with the same image in   *)
(* P0 differ by the image of an element of a subgroup K0 of G, and operators *)
(* a1 t, a0 t, act t on the three groups (t in D) that pmap and imap         *)
(* respect. If the statement "x in the subgroup, a t x / x in N for all t in *)
(* J ==> x in N" holds for the subgroups N of C0 in P0 and of K0 in G that   *)
(* the operators map to themselves, it holds for those of C1 in P1.          *)

let GROUP_DISPLACEMENT_SUBGROUP_EXTENSION = prove
 (`!(P1:B group) (P0:C group) (G:A group) (pmap:B->C) (imap:A->B)
    (C1:B->bool) (C0:C->bool) (K0:A->bool) (D:W->bool) (J:W->bool)
    (a1:W->B->B) (a0:W->C->C) (act:W->A->A).
        group_homomorphism (P1,P0) pmap /\ group_homomorphism (G,P1) imap /\
        J SUBSET D /\ C1 subgroup_of P1 /\ K0 subgroup_of G /\
        (!t. t IN D ==> group_homomorphism (P1,P1) (a1 t)) /\
        (!t y. t IN D /\ y IN C1 ==> a1 t y IN C1) /\
        (!t y. t IN D /\ y IN C1 ==> pmap(a1 t y) = a0 t (pmap y)) /\
        (!t u. t IN D /\ u IN K0 ==> a1 t (imap u) = imap(act t u)) /\
        (!t u. t IN D /\ u IN K0 ==> act t u IN K0) /\
        (!y. y IN C1 ==> pmap y IN C0) /\
        (!x y. x IN C1 /\ y IN C1 /\ pmap x = pmap y
               ==> ?w. w IN K0 /\
                       group_mul P1 (group_inv P1 y) x = imap w) /\
        (!N x. N subgroup_of P0 /\ N SUBSET C0 /\
               (!t y. t IN D /\ y IN N ==> a0 t y IN N) /\
               x IN C0 /\
               (!t. t IN J ==> group_div P0 (a0 t x) x IN N)
               ==> x IN N) /\
        (!N q. N subgroup_of G /\ N SUBSET K0 /\
               (!t y. t IN D /\ y IN N ==> act t y IN N) /\
               q IN K0 /\
               (!t. t IN J ==> group_div G (act t q) q IN N)
               ==> q IN N)
        ==> !N x. N subgroup_of P1 /\ N SUBSET C1 /\
                  (!t y. t IN D /\ y IN N ==> a1 t y IN N) /\
                  x IN C1 /\
                  (!t. t IN J ==> group_div P1 (a1 t x) x IN N)
                  ==> x IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["hpr"; "hinj"; "jd"; "c1sub"; "ksub"; "ha1"; "c1st"; "pra"; "a1inj";
    "kst"; "prc"; "ker"; "ih"; "one"]) THEN
  MAP_EVERY X_GEN_TAC [`N:B->bool`; `x:B`] THEN
  DISCH_THEN(mg_pa_kernel_labels ["nsub"; "nc"; "nst"; "xc"; "xd"]) THEN
  USE_THEN "jd" (LABEL_TAC "jd1" o GEN_REWRITE_RULE I [SUBSET]) THEN
  USE_THEN "nc" (LABEL_TAC "nc1" o GEN_REWRITE_RULE I [SUBSET]) THEN
  USE_THEN "c1sub" (LABEL_TAC "c1car" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  USE_THEN "ksub" (LABEL_TAC "kcar" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(x:B) IN group_carrier P1` (LABEL_TAC "xcar") THENL
   [USE_THEN "c1car" MATCH_MP_TAC THEN USE_THEN "xc" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the projection of N *)
  SUBGOAL_THEN `IMAGE (pmap:B->C) N subgroup_of P0` (LABEL_TAC "s1") THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `P1:B group` THEN
    USE_THEN "hpr" (fun th -> USE_THEN "nsub" (fun th' ->
      REWRITE_TAC[th; th']));
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (pmap:B->C) N SUBSET C0` (LABEL_TAC "s2") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN USE_THEN "prc" MATCH_MP_TAC THEN
    USE_THEN "nc1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN D /\ y IN IMAGE (pmap:B->C) N
          ==> (a0:W->C->C) t y IN IMAGE pmap N`
  (LABEL_TAC "s3") THENL
   [MAP_EVERY X_GEN_TAC [`t:W`; `y0:C`] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `(a1:W->B->B) t y` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "pra" MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "nc1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "nst" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pmap:B->C) x IN C0` (LABEL_TAC "s4") THENL
   [USE_THEN "prc" MATCH_MP_TAC THEN USE_THEN "xc" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN J
        ==> group_div P0 ((a0:W->C->C) t ((pmap:B->C) x)) (pmap x) IN
            IMAGE pmap N`
  (LABEL_TAC "s5") THENL
   [X_GEN_TAC `t:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:W) IN D` ASSUME_TAC THENL
     [USE_THEN "jd1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(a1:W->B->B) t x IN group_carrier P1` ASSUME_TAC THENL
     [USE_THEN "c1car" MATCH_MP_TAC THEN USE_THEN "c1st" MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "xc" ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `group_div P1 ((a1:W->B->B) t x) x` THEN CONJ_TAC THENL
     [USE_THEN "hpr" (MP_TAC o SPECL [`(a1:W->B->B) t x`; `x:B`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; USE_THEN "xcar" ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "pra" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "xc" ACCEPT_TAC];
      USE_THEN "xd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPECL [`IMAGE (pmap:B->C) N`; `(pmap:B->C) x`]) THEN
  ANTS_TAC THENL
   [USE_THEN "s1" (fun t1 -> USE_THEN "s2" (fun t2 -> USE_THEN "s3"
     (fun t3 -> USE_THEN "s4" (fun t4 -> USE_THEN "s5" (fun t5 ->
        REWRITE_TAC[t1; t2; t4] THEN CONJ_TAC THENL
         [ACCEPT_TAC t3; ACCEPT_TAC t5])))));
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "pxy") (LABEL_TAC "yn"))) THEN
  SUBGOAL_THEN `(y:B) IN C1` (LABEL_TAC "yc") THENL
   [USE_THEN "nc1" MATCH_MP_TAC THEN USE_THEN "yn" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier P1` (LABEL_TAC "ycar") THENL
   [USE_THEN "c1car" MATCH_MP_TAC THEN USE_THEN "yc" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ker" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
  ANTS_TAC THENL
   [USE_THEN "xc" (fun t1 -> USE_THEN "yc" (fun t2 -> USE_THEN "pxy"
     (fun t3 -> REWRITE_TAC[t1; t2; t3])));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 (LABEL_TAC "wk") (LABEL_TAC "weq"))) THEN
  SUBGOAL_THEN `(w:A) IN group_carrier G` (LABEL_TAC "wcar") THENL
   [USE_THEN "kcar" MATCH_MP_TAC THEN USE_THEN "wk" ACCEPT_TAC; ALL_TAC] THEN
  (* the elements u of K0 with imap u in N *)
  ABBREV_TAC
   `N2 = (K0:A->bool) INTER
         {u | u IN group_carrier G /\ (imap:A->B) u IN N}` THEN
  SUBGOAL_THEN `(N2:A->bool) subgroup_of G` (LABEL_TAC "f1") THENL
   [EXPAND_TAC "N2" THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    CONJ_TAC THENL [USE_THEN "ksub" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `P1:B group` THEN
    USE_THEN "hinj" (fun th -> USE_THEN "nsub" (fun th' ->
      REWRITE_TAC[th; th']));
    ALL_TAC] THEN
  SUBGOAL_THEN `(N2:A->bool) SUBSET K0` (LABEL_TAC "f2") THENL
   [EXPAND_TAC "N2" THEN REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN N2 <=> u IN K0 /\ u IN group_carrier G /\ (imap:A->B) u IN N`
  (LABEL_TAC "n2") THENL
   [EXPAND_TAC "N2" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t u. t IN D /\ u IN N2 ==> (act:W->A->A) t u IN N2`
  (LABEL_TAC "f3") THENL
   [MAP_EVERY X_GEN_TAC [`t:W`; `u:A`] THEN
    USE_THEN "n2" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:W->A->A) t u IN K0` ASSUME_TAC THENL
     [USE_THEN "kst" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "kcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "a1inj" (MP_TAC o SPECL [`t:W`; `u:A`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "nst" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN J ==> group_div G ((act:W->A->A) t w) w IN N2`
  (LABEL_TAC "f5") THENL
   [X_GEN_TAC `t:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:W) IN D` ASSUME_TAC THENL
     [USE_THEN "jd1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(act:W->A->A) t w IN K0` ASSUME_TAC THENL
     [USE_THEN "kst" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "wk" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(act:W->A->A) t w IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "kcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `group_div G ((act:W->A->A) t w) w IN K0` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      USE_THEN "ksub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "wk" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "n2" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "kcar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "hinj" (MP_TAC o SPECL [`(act:W->A->A) t w`; `w:A`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "wcar" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "a1inj" (MP_TAC o SPECL [`t:W`; `w:A`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "wk" ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "weq" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(a1:W->B->B) t x IN group_carrier P1 /\ a1 t y IN group_carrier P1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "c1car" MATCH_MP_TAC THEN
      USE_THEN "c1st" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "xc" ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; USE_THEN "yc" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a1:W->B->B) t (group_mul P1 (group_inv P1 y) x) =
      group_mul P1 (group_inv P1 (a1 t y)) (a1 t x)`
    SUBST1_TAC THENL
     [USE_THEN "ha1" (MP_TAC o SPEC `t:W`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_inv P1 (y:B) IN group_carrier P1` ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN USE_THEN "ycar" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "xcar" (fun xc -> USE_THEN "ycar" (fun yc ->
        ASM_SIMP_TAC[xc; yc]));
      ALL_TAC] THEN
    MP_TAC(ISPECL [`P1:B group`; `(a1:W->B->B) t y`; `(a1:W->B->B) t x`;
                   `x:B`; `y:B`] GROUP_DIV_MUL_INV_SHUFFLE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "xcar" ACCEPT_TAC; USE_THEN "ycar" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    USE_THEN "nsub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_INV THEN
      USE_THEN "nsub" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nst" MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "yn" ACCEPT_TAC];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      USE_THEN "nsub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [USE_THEN "xd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "yn" ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "one" (MP_TAC o SPECL [`N2:A->bool`; `w:A`]) THEN
  ANTS_TAC THENL
   [USE_THEN "f1" (fun t1 -> USE_THEN "f2" (fun t2 -> USE_THEN "wk"
     (fun t4 -> REWRITE_TAC[t1; t2; t4]))) THEN
    CONJ_TAC THENL
     [USE_THEN "f3" ACCEPT_TAC; USE_THEN "f5" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "n2" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "weq" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`P1:B group`; `x:B`; `y:B`] GROUP_MUL_INV_MUL_CANCEL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "xcar" ACCEPT_TAC; USE_THEN "ycar" ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN
  USE_THEN "nsub" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [USE_THEN "yn" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

(* The step from the tuples over ix to the tuples over c INSERT ix.          *)

let PRODUCT_GROUP_DISPLACEMENT_SUBGROUP_INSERT = prove
 (`!(G:A group) (K0:A->bool) (D:W->bool) (J:W->bool) (act:W->A->A)
    (c:X) (ix:X->bool).
        K0 subgroup_of G /\ J SUBSET D /\
        (!t. t IN D ==> group_homomorphism (G,G) (act t)) /\
        (!t u. t IN D /\ u IN K0 ==> act t u IN K0) /\
        (!N q. N subgroup_of G /\ N SUBSET K0 /\
               (!t y. t IN D /\ y IN N ==> act t y IN N) /\
               q IN K0 /\
               (!t. t IN J ==> group_div G (act t q) q IN N)
               ==> q IN N) /\
        (!N x. N subgroup_of product_group ix (\j. G) /\
               N SUBSET cartesian_product ix (\j. K0) /\
               (!t y. t IN D /\ y IN N
                      ==> RESTRICTION ix (\j. act t (y j)) IN N) /\
               x IN cartesian_product ix (\j. K0) /\
               (!t. t IN J
                    ==> group_div (product_group ix (\j. G))
                          (RESTRICTION ix (\j. act t (x j))) x IN N)
               ==> x IN N)
        ==> !N x. N subgroup_of product_group (c INSERT ix) (\j. G) /\
                  N SUBSET cartesian_product (c INSERT ix) (\j. K0) /\
                  (!t y. t IN D /\ y IN N
                         ==> RESTRICTION (c INSERT ix) (\j. act t (y j))
                             IN N) /\
                  x IN cartesian_product (c INSERT ix) (\j. K0) /\
                  (!t. t IN J
                       ==> group_div (product_group (c INSERT ix) (\j. G))
                             (RESTRICTION (c INSERT ix) (\j. act t (x j))) x
                           IN N)
                  ==> x IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["ksub"; "jd"; "hom"; "kst"; "one"; "ih"]) THEN
  USE_THEN "ksub" (LABEL_TAC "kcar" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (product_group ((c:X) INSERT ix) (\j. (G:A group)),
      product_group ix (\j. G)) (RESTRICTION ix)`
  (LABEL_TAC "h1") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_PRODUCT_RESTRICTION THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     ((G:A group),product_group ((c:X) INSERT ix) (\j. G))
     (\u. RESTRICTION (c INSERT ix)
            (\j. if j = c then u else group_id G))`
  (LABEL_TAC "h2") THENL
   [MP_TAC(ISPECL [`(c:X) INSERT ix`; `\j:X. (G:A group)`; `c:X`]
      GROUP_HOMOMORPHISM_PRODUCT_INJECTION) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cartesian_product ((c:X) INSERT ix) (\j. (K0:A->bool)) subgroup_of
    product_group (c INSERT ix) (\j. (G:A group))`
  (LABEL_TAC "h4") THENL
   [REWRITE_TAC[CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
    USE_THEN "ksub" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN D
        ==> group_homomorphism
             (product_group ((c:X) INSERT ix) (\j. (G:A group)),
              product_group (c INSERT ix) (\j. G))
             (\y. RESTRICTION (c INSERT ix) (\j. (act:W->A->A) t (y j)))`
  (LABEL_TAC "h6") THENL
   [X_GEN_TAC `t:W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:X. (act:W->A->A) t`; `(c:X) INSERT ix`;
                   `\j:X. (G:A group)`; `\j:X. (G:A group)`]
      GROUP_HOMOMORPHISM_PRODUCT) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `i:X` THEN DISCH_TAC THEN USE_THEN "hom" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN D /\ y IN cartesian_product ((c:X) INSERT ix) (\j. K0)
          ==> RESTRICTION (c INSERT ix) (\j. (act:W->A->A) t (y j)) IN
              cartesian_product (c INSERT ix) (\j. K0)`
  (LABEL_TAC "h7") THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN USE_THEN "kst" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN D /\ y IN cartesian_product ((c:X) INSERT ix) (\j. K0)
          ==> RESTRICTION ix
                (RESTRICTION (c INSERT ix) (\j. (act:W->A->A) t (y j))) =
              RESTRICTION ix (\j. act t (RESTRICTION ix y j))`
  (LABEL_TAC "h8") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t u. t IN D /\ u IN K0
          ==> RESTRICTION ((c:X) INSERT ix)
                (\j. (act:W->A->A) t
                       (RESTRICTION (c INSERT ix)
                          (\j. if j = c then u else group_id G) j)) =
              RESTRICTION (c INSERT ix)
                (\j. if j = c then act t u else group_id G)`
  (LABEL_TAC "h9") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    USE_THEN "hom" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN cartesian_product ((c:X) INSERT ix) (\j. (K0:A->bool))
        ==> RESTRICTION ix y IN cartesian_product ix (\j. K0)`
  (LABEL_TAC "h11") THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
                IN_INSERT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN cartesian_product ((c:X) INSERT ix) (\j. K0) /\
          y IN cartesian_product (c INSERT ix) (\j. K0) /\
          RESTRICTION ix x = RESTRICTION ix y
          ==> ?w. w IN K0 /\
                  group_mul (product_group (c INSERT ix) (\j. (G:A group)))
                    (group_inv (product_group (c INSERT ix) (\j. G)) y) x =
                  RESTRICTION (c INSERT ix)
                    (\j. if j = c then w else group_id G)`
  (LABEL_TAC "h12") THENL
   [MAP_EVERY X_GEN_TAC [`x:X->A`; `y:X->A`] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xk"))
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yk"))
                      (LABEL_TAC "eq"))) THEN
    EXISTS_TAC `group_mul G (group_inv G ((y:X->A) c)) (x c)` THEN
    SUBGOAL_THEN `(x:X->A) c IN K0 /\ (y:X->A) c IN K0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "xk" MATCH_MP_TAC; USE_THEN "yk" MATCH_MP_TAC] THEN
      REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      USE_THEN "ksub" (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN
      USE_THEN "ksub" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `i:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(i:X) IN ix` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:X) IN c INSERT ix` THEN ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    USE_THEN "eq" (MP_TAC o SPEC `i:X`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN USE_THEN "kcar" MATCH_MP_TAC THEN
    USE_THEN "yk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`product_group ((c:X) INSERT ix) (\j. (G:A group))`;
    `product_group (ix:X->bool) (\j. (G:A group))`;
    `G:A group`;
    `RESTRICTION (ix:X->bool):(X->A)->(X->A)`;
    `\u:A. RESTRICTION ((c:X) INSERT ix)
             (\j. if j = c then u else group_id (G:A group))`;
    `cartesian_product ((c:X) INSERT ix) (\j. (K0:A->bool))`;
    `cartesian_product (ix:X->bool) (\j. (K0:A->bool))`;
    `K0:A->bool`; `D:W->bool`; `J:W->bool`;
    `\t y. RESTRICTION ((c:X) INSERT ix) (\j. (act:W->A->A) t (y j))`;
    `\t y. RESTRICTION (ix:X->bool) (\j. (act:W->A->A) t (y j))`;
    `act:W->A->A`]
   GROUP_DISPLACEMENT_SUBGROUP_EXTENSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "h1" (fun t1 -> USE_THEN "h2" (fun t2 -> USE_THEN "jd"
   (fun t3 -> USE_THEN "h4" (fun t4 -> USE_THEN "ksub" (fun t5 ->
      REWRITE_TAC[t1; t2; t3; t4; t5]))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "h6" ACCEPT_TAC; USE_THEN "h7" ACCEPT_TAC;
    USE_THEN "h8" ACCEPT_TAC; USE_THEN "h9" ACCEPT_TAC;
    USE_THEN "kst" ACCEPT_TAC; USE_THEN "h11" ACCEPT_TAC;
    USE_THEN "h12" ACCEPT_TAC; USE_THEN "ih" ACCEPT_TAC;
    USE_THEN "one" ACCEPT_TAC]);;

(* THE POWERS. If in a group G with a subgroup K0 and operators act t (t in  *)
(* D) that are endomorphisms of G mapping K0 to itself the statement         *)
(*   q in K0, act t q / q in N for all t in J  ==>  q in N                   *)
(* holds for every subgroup N of K0 that the operators map to itself, then   *)
(* for every finite index set the same holds for the tuples with components  *)
(* in K0 and every subgroup N of the power of G that the operators map to    *)
(* itself.                                                                   *)

let PRODUCT_GROUP_DISPLACEMENT_SUBGROUP = prove
 (`!(G:A group) (K0:A->bool) (D:W->bool) (J:W->bool) (act:W->A->A).
        K0 subgroup_of G /\ J SUBSET D /\
        (!t. t IN D ==> group_homomorphism (G,G) (act t)) /\
        (!t u. t IN D /\ u IN K0 ==> act t u IN K0) /\
        (!N q. N subgroup_of G /\ N SUBSET K0 /\
               (!t y. t IN D /\ y IN N ==> act t y IN N) /\
               q IN K0 /\
               (!t. t IN J ==> group_div G (act t q) q IN N)
               ==> q IN N)
        ==> !(ix:X->bool).
              FINITE ix
              ==> !N x. N subgroup_of product_group ix (\j. G) /\
                        (!t y. t IN D /\ y IN N
                               ==> RESTRICTION ix (\j. act t (y j)) IN N) /\
                        x IN group_carrier(product_group ix (\j. G)) /\
                        (!j. j IN ix ==> x j IN K0) /\
                        (!t. t IN J
                             ==> group_div (product_group ix (\j. G))
                                   (RESTRICTION ix (\j. act t (x j))) x
                                 IN N)
                        ==> x IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    mg_pa_kernel_labels ["ksub"; "jd"; "hom"; "kst"; "one"] th) THEN
  SUBGOAL_THEN
   `!(ix:X->bool).
        FINITE ix
        ==> !N x. N subgroup_of product_group ix (\j. (G:A group)) /\
                  N SUBSET cartesian_product ix (\j. K0) /\
                  (!t y. t IN D /\ y IN N
                         ==> RESTRICTION ix (\j. (act:W->A->A) t (y j))
                             IN N) /\
                  x IN cartesian_product ix (\j. K0) /\
                  (!t. t IN J
                       ==> group_div (product_group ix (\j. G))
                             (RESTRICTION ix (\j. act t (x j))) x IN N)
                  ==> x IN N`
  (LABEL_TAC "core") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[CARTESIAN_PRODUCT_EMPTY; IN_SING] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      SUBGOAL_THEN
       `(\i:X. (ARB:A)) = group_id(product_group {} (\j:X. (G:A group)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[PRODUCT_GROUP; FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY];
        MATCH_MP_TAC IN_SUBGROUP_ID THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`c:X`; `ix:X->bool`] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC PRODUCT_GROUP_DISPLACEMENT_SUBGROUP_INSERT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `ix:X->bool` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:(X->A)->bool`; `x:X->A`] THEN
  DISCH_THEN(mg_pa_kernel_labels ["nsub"; "nst"; "xcar"; "xk"; "xd"]) THEN
  USE_THEN "jd" (LABEL_TAC "jd1" o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `cartesian_product (ix:X->bool) (\j. (K0:A->bool)) subgroup_of
    product_group ix (\j. (G:A group))`
  (LABEL_TAC "csub") THENL
   [REWRITE_TAC[CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP] THEN
    USE_THEN "ksub" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:X->A) IN cartesian_product ix (\j. (K0:A->bool))`
  (LABEL_TAC "xc") THENL
   [USE_THEN "xcar" MP_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    USE_THEN "xk" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN D /\ y IN cartesian_product (ix:X->bool) (\j. (K0:A->bool))
          ==> RESTRICTION ix (\j. (act:W->A->A) t (y j)) IN
              cartesian_product ix (\j. K0)`
  (LABEL_TAC "cst") THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN USE_THEN "kst" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "core" (MP_TAC o SPEC `ix:X->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(N:(X->A)->bool) INTER cartesian_product ix (\j. (K0:A->bool))`;
    `x:X->A`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[IN_INTER]] THEN
  USE_THEN "xc" (fun th -> REWRITE_TAC[th; INTER_SUBSET]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN CONJ_TAC THENL
     [USE_THEN "nsub" ACCEPT_TAC; USE_THEN "csub" ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:W`; `y:X->A`] THEN REWRITE_TAC[IN_INTER] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "nst" MATCH_MP_TAC; USE_THEN "cst" MATCH_MP_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:W` THEN DISCH_TAC THEN REWRITE_TAC[IN_INTER] THEN
  CONJ_TAC THENL
   [USE_THEN "xd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_DIV THEN
  USE_THEN "csub" (fun t1 -> USE_THEN "xc" (fun t2 ->
    REWRITE_TAC[t1; t2])) THEN
  USE_THEN "cst" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "jd1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "xc" ACCEPT_TAC]);;

(* ========================================================================= *)
(* Two homomorphisms into a field with a nonarchimedean absolute value       *)
(* that are bounded by 1 and congruent modulo the open unit ball on a set    *)
(* s are congruent on the subring generated by s.                            *)
(* ========================================================================= *)

let RING_SUB_NEG_NEG = RING_RULE
 `!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_neg r a) (ring_neg r b) =
            ring_neg r (ring_sub r a b)`;;

let RING_SUB_ADD_ADD = RING_RULE
 `!(r:A ring) a1 a2 b1 b2.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        b1 IN ring_carrier r /\ b2 IN ring_carrier r
        ==> ring_sub r (ring_add r a1 a2) (ring_add r b1 b2) =
            ring_add r (ring_sub r a1 b1) (ring_sub r a2 b2)`;;

let RING_SUB_MUL_MUL = RING_RULE
 `!(r:A ring) a1 a2 b1 b2.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        b1 IN ring_carrier r /\ b2 IN ring_carrier r
        ==> ring_sub r (ring_mul r a1 a2) (ring_mul r b1 b2) =
            ring_add r (ring_mul r a1 (ring_sub r a2 b2))
                       (ring_mul r (ring_sub r a1 b1) b2)`;;

let REAL_MUL_LT_1_BOUND = prove
 (`!(u:real) (w:real).
        &0 <= u /\ u <= &1 /\ &0 <= w /\ w < &1 ==> u * w < &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `&1 * (w:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[REAL_MUL_LID]]);;

let RING_HOMOMORPHISMS_CONGRUENT_SUBRING = prove
 (`!(r:A ring) (c:C ring) gc (f1:A->C) f2 s.
        nonarchimedean_absolute_value c gc /\
        ring_homomorphism (r,c) f1 /\ ring_homomorphism (r,c) f2 /\
        (!x. x IN ring_carrier r ==> gc(f1 x) <= &1 /\ gc(f2 x) <= &1) /\
        (!x. x IN ring_carrier r /\ x IN s
             ==> gc(ring_sub c (f1 x) (f2 x)) < &1)
        ==> !x. x IN ring_carrier(subring_generated r s)
                ==> gc(ring_sub c (f1 x) (f2 x)) < &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels ["na"; "h1"; "h2"; "bd"; "gen"]) THEN
  USE_THEN "na" (LABEL_TAC "av" o
    MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r
        ==> (f1:A->C) x IN ring_carrier c /\ (f2:A->C) x IN ring_carrier c`
  (LABEL_TAC "car") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN
  CONJ_TAC THENL [USE_THEN "gen" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "h1" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    USE_THEN "h2" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    SIMP_TAC[RING_SUB_REFL; RING_0] THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
    REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "h1" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    USE_THEN "h2" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    SIMP_TAC[RING_SUB_REFL; RING_1] THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
    REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:A) IN ring_carrier r`)) THEN
    USE_THEN "h1" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    USE_THEN "h2" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    ASM_SIMP_TAC[RING_SUB_NEG_NEG; ABSOLUTE_VALUE_NEG; RING_SUB];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(x:A) IN ring_carrier r`)) THEN
    USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(y:A) IN ring_carrier r`)) THEN
    USE_THEN "h1" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    USE_THEN "h2" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    ASM_SIMP_TAC[RING_SUB_ADD_ADD] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC
     `max ((gc:C->real) (ring_sub c ((f1:A->C) x) ((f2:A->C) x)))
          (gc (ring_sub c (f1 y) (f2 y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
      ASM_SIMP_TAC[RING_SUB];
      ASM_REWRITE_TAC[REAL_MAX_LT]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(x:A) IN ring_carrier r`)) THEN
  USE_THEN "car" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(y:A) IN ring_carrier r`)) THEN
  USE_THEN "bd" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(x:A) IN ring_carrier r`)) THEN
  USE_THEN "bd" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(y:A) IN ring_carrier r`)) THEN
  USE_THEN "h1" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  USE_THEN "h2" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[RING_SUB_MUL_MUL] THEN
  SUBGOAL_THEN
   `ring_sub c ((f1:A->C) x) ((f2:A->C) x) IN ring_carrier c /\
    ring_sub c (f1 y) (f2 y) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC
   `max ((gc:C->real)
          (ring_mul c ((f1:A->C) x) (ring_sub c (f1 y) ((f2:A->C) y))))
        (gc (ring_mul c (ring_sub c (f1 x) (f2 x)) (f2 y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  USE_THEN "av" (fun th -> ASM_SIMP_TAC[REAL_MAX_LT;
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] ABSOLUTE_VALUE_MUL) th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MUL_LT_1_BOUND THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "av" (fun th ->
      ASM_SIMP_TAC[MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] ABSOLUTE_VALUE_POS)
                     th]);
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_MUL_LT_1_BOUND THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "av" (fun th ->
      ASM_SIMP_TAC[MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] ABSOLUTE_VALUE_POS)
                     th])]);;

(* ========================================================================= *)
(* The points of a finite flat Hopf algebra over a PID in an algebraically   *)
(* closed field of characteristic 0 and in a larger field.                   *)
(* ========================================================================= *)

let HOPF_POINT_GROUP_CHANGE_FIELD = prove
 (`!r w w' (u:A->D) (e:D->E) (s:B ring) h d c i.
        PID r /\ algebraically_closed_field w /\ ring_char w = 0 /\
        field w' /\ ring_homomorphism(r,w) u /\ ring_homomorphism(w,w') e /\
        hopf_algebra (r,s) h (d,c,i) /\
        finite_algebra (r,s) h /\ flat_algebra (r,s) h
        ==> group_isomorphism
             (hopf_point_group (r,s,w) (h,u) (d,c,i),
              hopf_point_group (r,s,w') (h,e o u) (d,c,i))
             (\p. RESTRICTION (ring_carrier s) (e o p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `ring_monomorphism(w,w') (e:D->E)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,w') ((e:D->E) o (u:A->D))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `w:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `w':E ring`;
                 `h:A->B`; `u:A->D`; `(e:D->E) o (u:A->D)`;
                 `d:B->(B#B->A)->bool`; `c:B->A`; `i:B->B`; `e:D->E`]
    HOPF_POINT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th)) THEN
  ASM_SIMP_TAC[HOPF_POINT_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM; HOPF_POINT_GROUP] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    MAP_EVERY X_GEN_TAC [`p:B->D`; `q:B->D`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(s:B ring)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w':E ring`; `h:A->B`;
                 `(e:D->E) o (u:A->D)`; `b:B->bool`]
    HOPF_POINTS_CARD_LE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`;
                 `u:A->D`; `d:B->(B#B->A)->bool`;
                 `c:B->A`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`]
    MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o rand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_ARITH_TAC);;

(* ========================================================================= *)
(* A finite flat Hopf algebra over Z_(p) at a place over p and its base      *)
(* change to Z_p.                                                            *)
(* ========================================================================= *)

(* The p-adic integers, the p-adic numbers, and the elements of the tensor   *)
(* product of a ring on B over a ring on A with the p-adic integers (for     *)
(* this file only).                                                          *)

new_type_abbrev("mgk_zp",`:num->int->bool`);;
new_type_abbrev("mgk_qp",`:(num->int->bool)#(num->int->bool)->bool`);;
new_type_abbrev("mgk_tp",`:(B#(num->int->bool)->A)->bool`);;

(* The comparison. k an algebraic closure of the rationals, (v,m) a place,   *)
(* emb an embedding of k into an algebraic closure c of Q_p with v the       *)
(* preimage of the unit ball, s a finite flat cocommutative Hopf algebra     *)
(* over Z_(p). Then s (x) Z_p is a Hopf algebra over Z_p with a finite       *)
(* basis, and there is an isomorphism psi from its points in c onto the      *)
(* points of s in k: equivariant through local_galois_to_global; if psi q is *)
(* congruent to the counit modulo m, q is congruent to the counit modulo the *)
(* open unit ball; and every point of s in k has its values in v.            *)

let HOPF_PLACE_PADIC_MODEL = prove
 (`!(k:A ring) p v m (c:C ring) (hc:mgk_qp->C) gc (emb:A->C)
    (s:B ring) hs dl e i.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        nonarchimedean_absolute_value c gc /\
        (!x. x IN ring_carrier c
             ==> (gc x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (hc o padic_integer_inclusion p) x)) /\
        ring_monomorphism(k,c) emb /\
        {x | x IN ring_carrier k /\
             integral_element (padic_integer_ring p,c)
              (hc o padic_integer_inclusion p) (emb x)} = v /\
        hopf_algebra (subring_generated k (rat_localized_at k p),s) hs
                     (dl,e,i) /\
        hopf_cocommutative (subring_generated k (rat_localized_at k p),s)
                           hs dl /\
        finite_algebra (subring_generated k (rat_localized_at k p),s) hs /\
        flat_algebra (subring_generated k (rat_localized_at k p),s) hs
        ==> ?(s':mgk_tp ring) hs' dl' e' i' b psi.
              hopf_algebra (padic_integer_ring p,s') hs' (dl',e',i') /\
              hopf_cocommutative (padic_integer_ring p,s') hs' dl' /\
              FINITE b /\
              module_basis (padic_integer_ring p)
               (algebra_module (padic_integer_ring p,s') hs') b /\
              group_isomorphism
               (hopf_point_group (padic_integer_ring p,s',c)
                  (hs',hc o padic_integer_inclusion p) (dl',e',i'),
                hopf_point_group
                  (subring_generated k (rat_localized_at k p),s,k)
                  (hs,(\x. x)) (dl,e,i)) psi /\
              (!t q. t IN group_carrier
                           (galois_group(padic_integer_ring p,c)
                             (hc o padic_integer_inclusion p)) /\
                     q IN hopf_points (padic_integer_ring p,s',c)
                           (hs',hc o padic_integer_inclusion p)
                     ==> psi(hopf_point_action s' t q) =
                         hopf_point_action s
                          (local_galois_to_global (k,c) emb t) (psi q)) /\
              (!q. q IN hopf_points (padic_integer_ring p,s',c)
                         (hs',hc o padic_integer_inclusion p) /\
                   (!a. a IN ring_carrier s
                        ==> ring_sub k (psi q a) (e a) IN m)
                   ==> !x. x IN ring_carrier s'
                           ==> gc(ring_sub c (q x)
                                   ((hc o padic_integer_inclusion p)
                                    (e' x))) < &1) /\
              (!q a. q IN hopf_points
                           (subring_generated k (rat_localized_at k p),s,k)
                           (hs,(\x. x)) /\
                     a IN ring_carrier s
                     ==> q a IN v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["ch0"; "kac"; "gal"; "pr"; "vs"; "mm"; "cac"; "calg"; "na"; "ball";
    "emb"; "vdef"; "hopf"; "coc"; "fin"; "flat"]) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "emb" (LABEL_TAC "ehom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "calg" (LABEL_TAC "cext" o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  (* the maximal ideal is the preimage of the open unit ball *)
  SUBGOAL_THEN `!z. z IN m ==> (gc:C->real)((emb:A->C) z) < &1`
  (LABEL_TAC "mlt") THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `(gc:C->real) o (emb:A->C)`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_ABSOLUTE_VALUE) THEN
    ANTS_TAC THENL
     [USE_THEN "vs" (fun t1 -> USE_THEN "mm" (fun t2 ->
        REWRITE_TAC[t1; t2])) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `c:C ring` THEN
        USE_THEN "emb" (fun t1 -> USE_THEN "na" (fun t2 ->
          REWRITE_TAC[t1; t2]));
        ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "vdef" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      USE_THEN "ball" MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      USE_THEN "ehom" (fun th -> ASM_REWRITE_TAC[th]);
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* Z_p inside c *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`; `hc:mgk_qp->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ANTS_TAC THENL
   [USE_THEN "pr" (fun t1 -> USE_THEN "cext" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "umono" o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "umono" (LABEL_TAC "uhom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* Z_(p) inside k and its map to Z_p *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ANTS_TAC THENL
   [USE_THEN "ch0" (fun t1 -> USE_THEN "pr" (fun t2 ->
      ASM_REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "zsub" (CONJUNCT1 th) THEN
                       LABEL_TAC "rpid" (el 3 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`; `hc:mgk_qp->C`; `k:A ring`;
                 `emb:A->C`] PADIC_EMBEDDING_RAT_LOCALIZED_AT) THEN
  ANTS_TAC THENL
   [USE_THEN "ch0" (fun t1 -> USE_THEN "pr" (fun t2 -> USE_THEN "calg"
     (fun t3 -> USE_THEN "emb" (fun t4 ->
        ASM_REWRITE_TAC[t1; t2; t3; t4]))));
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zimg" o CONJUNCT2) THEN
  ABBREV_TAC `u = (hc:mgk_qp->C) o padic_integer_inclusion p` THEN
  ABBREV_TAC `zs = rat_localized_at (k:A ring) p` THEN
  ABBREV_TAC `rz = subring_generated (k:A ring) zs` THEN
  SUBGOAL_THEN `ring_carrier (rz:A ring) = zs` (LABEL_TAC "rcar") THENL
   [EXPAND_TAC "rz" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    USE_THEN "zsub" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rz:A ring,c) (emb:A->C)`
  (LABEL_TAC "rzc") THENL
   [EXPAND_TAC "rz" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    USE_THEN "ehom" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rz:A ring,k) (\x:A. x)`
  (LABEL_TAC "rincl") THENL
   [EXPAND_TAC "rz" THEN REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier (rz:A ring) ==> x IN ring_carrier k`
  (LABEL_TAC "rzk") THENL
   [EXPAND_TAC "rz" THEN REWRITE_TAC[GSYM SUBSET] THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`emb:A->C`; `u:mgk_zp->C`; `rz:A ring`;
                 `padic_integer_ring p`; `c:C ring`]
    RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [USE_THEN "rzc" (fun t1 -> USE_THEN "umono" (fun t2 -> USE_THEN "rcar"
     (fun t3 -> REWRITE_TAC[t1; t2; t3]))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "zimg" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fz:A->mgk_zp`
   (CONJUNCTS_THEN2 (LABEL_TAC "fzh") (LABEL_TAC "fzu"))) THEN
  (* the base change to Z_p *)
  USE_THEN "hopf" (LABEL_TAC "hsh" o CONJUNCT1 o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`; `dl:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_ALGEBRA_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`; `dl:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_COCOMMUTATIVE_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`]
    FINITE_ALGEBRA_BASE_CHANGE_RIGHT) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`]
    FLAT_ALGEBRA_BASE_CHANGE_RIGHT) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`]
    TENSOR_RING_SUBRING_GENERATED) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `hs:A->B`; `fz:A->mgk_zp`; `e:B->A`]
    BASE_CHANGE_COUNIT) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `padic_integer_ring p`;
                 `c:C ring`; `hs:A->B`; `fz:A->mgk_zp`; `u:mgk_zp->C`;
                 `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP_BASE_CHANGE) THEN
  USE_THEN "hopf" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s' = tensor_ring (rz:A ring,s:B ring,padic_integer_ring p)
                     (hs:A->B,fz:A->mgk_zp)` THEN
  ABBREV_TAC
   `il = tensor_ring_inl (rz:A ring,s:B ring,padic_integer_ring p)
                         (hs:A->B,fz:A->mgk_zp)` THEN
  ABBREV_TAC
   `hs' = tensor_ring_inr (rz:A ring,s:B ring,padic_integer_ring p)
                          (hs:A->B,fz:A->mgk_zp)` THEN
  ABBREV_TAC
   `dl' = base_change_comul (rz:A ring,s:B ring,padic_integer_ring p)
                            (hs:A->B,fz:A->mgk_zp) dl` THEN
  ABBREV_TAC
   `e' = base_change_counit (rz:A ring,s:B ring,padic_integer_ring p)
                            (hs:A->B,fz:A->mgk_zp) e` THEN
  ABBREV_TAC
   `i' = base_change_antipode (rz:A ring,s:B ring,padic_integer_ring p)
                              (hs:A->B,fz:A->mgk_zp) i` THEN
  DISCH_THEN(LABEL_TAC "beta") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e'alg") (LABEL_TAC "e'il")) THEN
  DISCH_THEN(LABEL_TAC "ilh") THEN
  DISCH_THEN(LABEL_TAC "tgen") THEN
  DISCH_THEN(LABEL_TAC "flat'") THEN
  DISCH_THEN(LABEL_TAC "fin'") THEN
  DISCH_THEN(LABEL_TAC "coc'") THEN
  DISCH_THEN(LABEL_TAC "hopf'") THEN
  USE_THEN "hopf'" (LABEL_TAC "hs'h" o CONJUNCT1 o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` (LABEL_TAC "zpid") THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s':mgk_tp ring`;
                 `hs':mgk_zp->mgk_tp`] FINITE_FLAT_ALGEBRA_PID) THEN
  ANTS_TAC THENL
   [USE_THEN "zpid" (fun t1 -> USE_THEN "fin'" (fun t2 -> USE_THEN "flat'"
     (fun t3 -> REWRITE_TAC[t1; t2; t3])));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:mgk_tp->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bfin")
     (CONJUNCTS_THEN2 (LABEL_TAC "bbas") (K ALL_TAC)))) THEN
  (* the three isomorphisms of point groups *)
  SUBGOAL_THEN `ring_homomorphism (rz:A ring,c) ((emb:A->C) o (\x:A. x))`
  (LABEL_TAC "rzc2") THENL
   [REWRITE_TAC[o_DEF; ETA_AX] THEN USE_THEN "rzc" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `c:C ring`; `hs:A->B`;
                 `(emb:A->C) o (\x:A. x)`; `(u:mgk_zp->C) o (fz:A->mgk_zp)`;
                 `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP_STRUCTURE_EQ) THEN
  ANTS_TAC THENL
   [USE_THEN "hopf" (fun t1 -> USE_THEN "rzc2" (fun t2 ->
      REWRITE_TAC[t1; t2])) THEN
    REWRITE_TAC[o_THM] THEN USE_THEN "fzu" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "iota" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`rz:A ring`; `k:A ring`; `c:C ring`; `\x:A. x`;
                 `emb:A->C`; `s:B ring`; `hs:A->B`;
                 `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP_CHANGE_FIELD) THEN
  ANTS_TAC THENL
   [USE_THEN "rpid" (fun t1 -> USE_THEN "kac" (fun t2 -> USE_THEN "ch0"
     (fun t3 -> USE_THEN "rincl" (fun t4 -> USE_THEN "ehom" (fun t5 ->
      USE_THEN "hopf" (fun t6 -> USE_THEN "fin" (fun t7 -> USE_THEN "flat"
       (fun t8 -> ASM_REWRITE_TAC[t1; t2; t3; t4; t5; t6; t7; t8]))))))));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ginv:(B->C)->(B->A)` (LABEL_TAC "gg") o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  ABBREV_TAC
   `Pp = hopf_point_group (padic_integer_ring p,s':mgk_tp ring,c:C ring)
          (hs':mgk_zp->mgk_tp,u:mgk_zp->C) (dl',e',i')` THEN
  ABBREV_TAC
   `Pk = hopf_point_group (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x:A. x))
          (dl,e,i)` THEN
  ABBREV_TAC
   `Pc = hopf_point_group (rz:A ring,s:B ring,c:C ring)
          (hs:A->B,(emb:A->C) o (\x:A. x)) (dl,e,i)` THEN
  ABBREV_TAC
   `psi = (ginv:(B->C)->(B->A)) o (\q:B->C. q) o
          (\q:mgk_tp->C. RESTRICTION (ring_carrier (s:B ring)) (q o il))`
  THEN
  SUBGOAL_THEN `group_isomorphism (Pp,Pk) (psi:(mgk_tp->C)->(B->A))`
  (LABEL_TAC "psiiso") THENL
   [EXPAND_TAC "psi" THEN MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `Pc:(B->C) group` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `hopf_point_group (rz:A ring,s:B ring,c:C ring)
          (hs:A->B,(u:mgk_zp->C) o (fz:A->mgk_zp)) (dl,e,i)` THEN
      CONJ_TAC THENL
       [USE_THEN "beta" ACCEPT_TAC; USE_THEN "iota" ACCEPT_TAC];
      MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM_ALT THEN
      EXISTS_TAC `\q:B->A. RESTRICTION (ring_carrier (s:B ring))
                             ((emb:A->C) o q)` THEN
      USE_THEN "gg" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "psiiso" (mg_pa_kernel_labels ["psihom"; "psiimg"; "psiinj"] o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s':mgk_tp ring`; `c:C ring`;
                 `hs':mgk_zp->mgk_tp`; `u:mgk_zp->C`;
                 `dl':mgk_tp->(mgk_tp#mgk_tp->mgk_zp)->bool`;
                 `e':mgk_tp->mgk_zp`; `i':mgk_tp->mgk_tp`]
    HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `k:A ring`; `hs:A->B`;
                 `\x:A. x`; `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "pkcar" o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "ppcar" o CONJUNCT1) THEN
  USE_THEN "gg" (LABEL_TAC "gg4" o last o CONJUNCTS o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  USE_THEN "beta" (LABEL_TAC "bimg" o
    GEN_REWRITE_RULE I [SUBSET] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "iota" (LABEL_TAC "iimg" o
    GEN_REWRITE_RULE I [SUBSET] o REWRITE_RULE[IMAGE_ID] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  (* the relation between a point q of s' and psi q *)
  SUBGOAL_THEN
   `!q a. q IN hopf_points (padic_integer_ring p,s':mgk_tp ring,c:C ring)
                 (hs':mgk_zp->mgk_tp,u:mgk_zp->C) /\
          a IN ring_carrier (s:B ring)
          ==> (emb:A->C) ((psi:(mgk_tp->C)->(B->A)) q a) = q (il a)`
  (LABEL_TAC "rel") THENL
   [MAP_EVERY X_GEN_TAC [`q:mgk_tp->C`; `a:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier (s:B ring)) ((q:mgk_tp->C) o il) IN
      group_carrier (Pc:(B->C) group)`
    ASSUME_TAC THENL
     [USE_THEN "iimg" MATCH_MP_TAC THEN USE_THEN "bimg" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `q:mgk_tp->C` THEN
      USE_THEN "ppcar" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "gg4" (MP_TAC o SPEC
     `RESTRICTION (ring_carrier (s:B ring)) ((q:mgk_tp->C) o il)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `a:B`) THEN
    EXPAND_TAC "psi" THEN REWRITE_TAC[RESTRICTION; o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN hopf_points (padic_integer_ring p,s':mgk_tp ring,c:C ring)
              (hs':mgk_zp->mgk_tp,u:mgk_zp->C)
        ==> (psi:(mgk_tp->C)->(B->A)) q IN
            hopf_points (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x. x))`
  (LABEL_TAC "psipt") THENL
   [X_GEN_TAC `q:mgk_tp->C` THEN DISCH_TAC THEN
    USE_THEN "pkcar" (SUBST1_TAC o SYM) THEN
    USE_THEN "psiimg" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "ppcar" (fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q a. q IN hopf_points (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x. x)) /\
          a IN ring_carrier s
          ==> (q:B->A) a IN ring_carrier k`
  (LABEL_TAC "ptk") THENL
   [REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q x. q IN hopf_points (padic_integer_ring p,s':mgk_tp ring,c:C ring)
                 (hs':mgk_zp->mgk_tp,u:mgk_zp->C) /\
          x IN ring_carrier s'
          ==> (q:mgk_tp->C) x IN ring_carrier c /\ (gc:C->real) (q x) <= &1`
  (LABEL_TAC "ptc") THENL
   [MAP_EVERY X_GEN_TAC [`q:mgk_tp->C`; `x:mgk_tp`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s':mgk_tp ring`; `c:C ring`;
                   `hs':mgk_zp->mgk_tp`; `u:mgk_zp->C`; `q:mgk_tp->C`;
                   `x:mgk_tp`] ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL) THEN
    ANTS_TAC THENL
     [USE_THEN "fin'" (fun t1 -> USE_THEN "uhom" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2])) THEN
      UNDISCH_TAC
       `(q:mgk_tp->C) IN hopf_points (padic_integer_ring p,s',c) (hs',u)` THEN
      SIMP_TAC[IN_HOPF_POINTS];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ball" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  (* psi is equivariant through local_galois_to_global *)
  SUBGOAL_THEN
   `!t q. t IN group_carrier
                (galois_group(padic_integer_ring p,c:C ring) (u:mgk_zp->C)) /\
          q IN hopf_points (padic_integer_ring p,s':mgk_tp ring,c)
                (hs':mgk_zp->mgk_tp,u)
          ==> (psi:(mgk_tp->C)->(B->A)) (hopf_point_action s' t q) =
              hopf_point_action (s:B ring)
               (local_galois_to_global (k:A ring,c) (emb:A->C) t) (psi q)`
  (LABEL_TAC "c6") THENL
   [MAP_EVERY X_GEN_TAC [`t:C->C`; `q:mgk_tp->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_point_action (s':mgk_tp ring) (t:C->C) (q:mgk_tp->C) IN
      hopf_points (padic_integer_ring p,s',c) (hs':mgk_zp->mgk_tp,u:mgk_zp->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN
      USE_THEN "hs'h" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `emb:A->C`; `t:C->C`]
      LOCAL_GALOIS_TO_GLOBAL) THEN
    ANTS_TAC THENL
     [USE_THEN "gal" (fun t1 -> USE_THEN "emb" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2])) THEN
      UNDISCH_TAC
       `(t:C->C) IN group_carrier
          (galois_group(padic_integer_ring p,c) (u:mgk_zp->C))` THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      ALL_TAC] THEN
    ABBREV_TAC
     `sg = local_galois_to_global (k:A ring,c:C ring) (emb:A->C) t` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgg") (LABEL_TAC "sge")) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (sg:A->A) x IN ring_carrier k`
    (LABEL_TAC "sgk") THENL
     [USE_THEN "sgg" MP_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
      MESON_TAC[PERMUTES_IN_IMAGE];
      ALL_TAC] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier (s:B ring)` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "psipt" (MP_TAC o SPEC
       `hopf_point_action (s':mgk_tp ring) (t:C->C) (q:mgk_tp->C)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[IN_HOPF_POINTS]];
      REWRITE_TAC[hopf_point_action; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(psi:(mgk_tp->C)->(B->A)) (hopf_point_action s' (t:C->C) q) a IN
      ring_carrier k /\
      psi q a IN ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "ptk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "psipt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(il:B->mgk_tp) a IN ring_carrier (s':mgk_tp ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN
      USE_THEN "ilh" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [hopf_point_action] THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    USE_THEN "emb" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sgk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "rel" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "sge" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "rel" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM];
    ALL_TAC] THEN
  (* congruent to the counit modulo m ==> modulo the open unit ball *)
  USE_THEN "hopf" (LABEL_TAC "ehomr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebra_homomorphism] o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  USE_THEN "na" (LABEL_TAC "av" o
    MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!q. q IN hopf_points (padic_integer_ring p,s':mgk_tp ring,c:C ring)
              (hs':mgk_zp->mgk_tp,u:mgk_zp->C) /\
        (!a. a IN ring_carrier (s:B ring)
             ==> ring_sub k ((psi:(mgk_tp->C)->(B->A)) q a) (e a) IN m)
        ==> !x. x IN ring_carrier s'
                ==> (gc:C->real)(ring_sub c (q x) (u (e' x))) < &1`
  (LABEL_TAC "c7") THENL
   [X_GEN_TAC `q:mgk_tp->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qpt") (LABEL_TAC "qm")) THEN
    USE_THEN "qpt" (STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    USE_THEN "e'alg" (STRIP_ASSUME_TAC o
      REWRITE_RULE[algebra_homomorphism]) THEN
    MP_TAC(ISPECL
     [`s':mgk_tp ring`; `c:C ring`; `gc:C->real`; `q:mgk_tp->C`;
      `(u:mgk_zp->C) o (e':mgk_tp->mgk_zp)`;
      `IMAGE (il:B->mgk_tp) (ring_carrier s) UNION
       IMAGE (hs':mgk_zp->mgk_tp) (ring_carrier (padic_integer_ring p))`]
     RING_HOMOMORPHISMS_CONGRUENT_SUBRING) THEN
    USE_THEN "tgen" (fun th -> REWRITE_TAC[th; o_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "na" (fun th -> ASM_REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_integer_ring p` THEN
      USE_THEN "uhom" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:mgk_tp` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ptc" (MP_TAC o SPECL [`q:mgk_tp->C`; `x:mgk_tp`]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [USE_THEN "qpt" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
          SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(e':mgk_tp->mgk_zp) x IN ring_carrier(padic_integer_ring p)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s':mgk_tp ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`; `u:mgk_zp->C`;
                     `(e':mgk_tp->mgk_zp) x`] INTEGRAL_ELEMENT_IMAGE) THEN
      USE_THEN "uhom" (fun th -> ASM_REWRITE_TAC[th]) THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
      USE_THEN "ball" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `x:mgk_tp` THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
      (X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
      (X_CHOOSE_THEN `z:mgk_zp`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THENL
     [USE_THEN "e'il" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `(e:B->A) a IN ring_carrier (rz:A ring)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:B ring` THEN
        USE_THEN "ehomr" (fun th -> ASM_REWRITE_TAC[th]);
        ALL_TAC] THEN
      USE_THEN "fzu" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "rel" (MP_TAC o SPECL [`q:mgk_tp->C`; `a:B`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "qpt" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `(psi:(mgk_tp->C)->(B->A)) q a IN ring_carrier k /\
        (e:B->A) a IN ring_carrier (k:A ring)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "ptk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "psipt" MATCH_MP_TAC THEN USE_THEN "qpt" ACCEPT_TAC;
          USE_THEN "rzk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "ehom" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
      USE_THEN "mlt" MATCH_MP_TAC THEN USE_THEN "qm" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(u:mgk_zp->C) z IN ring_carrier c` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `padic_integer_ring p` THEN
        USE_THEN "uhom" (fun th -> ASM_REWRITE_TAC[th]);
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL] THEN
      USE_THEN "av" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
      REWRITE_TAC[REAL_LT_01]];
    ALL_TAC] THEN
  (* the witnesses *)
  MAP_EVERY EXISTS_TAC
   [`s':mgk_tp ring`; `hs':mgk_zp->mgk_tp`;
    `dl':mgk_tp->(mgk_tp#mgk_tp->mgk_zp)->bool`; `e':mgk_tp->mgk_zp`;
    `i':mgk_tp->mgk_tp`; `b:mgk_tp->bool`; `psi:(mgk_tp->C)->(B->A)`] THEN
  USE_THEN "hopf'" (fun t1 -> USE_THEN "coc'" (fun t2 -> USE_THEN "bfin"
   (fun t3 -> USE_THEN "bbas" (fun t4 -> REWRITE_TAC[t1; t2; t3; t4])))) THEN
  USE_THEN "psiiso" MP_TAC THEN EXPAND_TAC "Pp" THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "c6" (fun t1 -> USE_THEN "c7" (fun t2 -> REWRITE_TAC[t1; t2])) THEN
  (* the values of the points of s in k lie in v *)
  MAP_EVERY X_GEN_TAC [`q0:B->A`; `a:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?q:mgk_tp->C.
        q IN hopf_points (padic_integer_ring p,s':mgk_tp ring,c:C ring)
              (hs':mgk_zp->mgk_tp,u:mgk_zp->C) /\
        (psi:(mgk_tp->C)->(B->A)) q = q0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "psiimg" MP_TAC THEN
    USE_THEN "pkcar" (fun t1 -> USE_THEN "ppcar" (fun t2 ->
      REWRITE_TAC[t1; t2])) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `q0:B->A`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "vdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [USE_THEN "ptk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(il:B->mgk_tp) a IN ring_carrier (s':mgk_tp ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN
    USE_THEN "ilh" (fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "rel" (MP_TAC o SPECL [`q:mgk_tp->C`; `a:B`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `q0:B->A`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ptc" (MP_TAC o SPECL [`q:mgk_tp->C`; `(il:B->mgk_tp) a`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  USE_THEN "ball" (fun th -> ASM_SIMP_TAC[GSYM th]));;

(* The equations of the abbreviations with the given names, as rewrites of   *)
(* the goal from the long form to the name.                                  *)

let mg_pa_kernel_fold (names:string list) : tactic =
  fun (asl,w) ->
    let ths = filter (fun th ->
      let c = concl th in
      is_eq c && is_var(rhs c) && mem (fst(dest_var(rhs c))) names)
      (map snd asl) in
    PURE_REWRITE_TAC ths (asl,w);;

(* THE STATEMENT AT A PLACE, FOR ONE HOPF ALGEBRA. A point q congruent to    *)
(* the counit modulo m whose displacements by the inertia group of the       *)
(* place lie in a subgroup N of the points that the decomposition group maps *)
(* to itself lies in N. (p odd; the points are killed by a power of p.)      *)

let HOPF_POINTS_PLACE_INERTIA_QUOTIENT_TRIVIAL = prove
 (`!(k:A ring) p v m (s:B ring) hs dl e i n N q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        hopf_algebra (subring_generated k (rat_localized_at k p),s) hs
                     (dl,e,i) /\
        hopf_cocommutative (subring_generated k (rat_localized_at k p),s)
                           hs dl /\
        finite_algebra (subring_generated k (rat_localized_at k p),s) hs /\
        flat_algebra (subring_generated k (rat_localized_at k p),s) hs /\
        (!x. x IN hopf_points
                   (subring_generated k (rat_localized_at k p),s,k)
                   (hs,(\x. x))
             ==> group_pow
                  (hopf_point_group
                    (subring_generated k (rat_localized_at k p),s,k)
                    (hs,(\x. x)) (dl,e,i)) x (p EXP n) =
                 group_id
                  (hopf_point_group
                    (subring_generated k (rat_localized_at k p),s,k)
                    (hs,(\x. x)) (dl,e,i))) /\
        N subgroup_of
        hopf_point_group (subring_generated k (rat_localized_at k p),s,k)
                         (hs,(\x. x)) (dl,e,i) /\
        (!t y. t IN group_carrier
                     (decomposition_group(subfield_generated k {},k) I m) /\
               y IN N
               ==> hopf_point_action s t y IN N) /\
        q IN hopf_points (subring_generated k (rat_localized_at k p),s,k)
                         (hs,(\x. x)) /\
        (!a. a IN ring_carrier s ==> ring_sub k (q a) (e a) IN m) /\
        (!t. t IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> group_div
                  (hopf_point_group
                    (subring_generated k (rat_localized_at k p),s,k)
                    (hs,(\x. x)) (dl,e,i))
                  (hopf_point_action s t q) q IN N)
        ==> q IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["kac"; "ch0"; "gal"; "pr"; "p2"; "vlo"; "hopf"; "coc"; "fin"; "flat";
    "tors"; "nsub"; "nst"; "qpt"; "qm"; "qd"]) THEN
  SUBGOAL_THEN `3 <= p` (LABEL_TAC "p3") THENL
   [USE_THEN "pr" (MP_TAC o MATCH_MP PRIME_GE_2) THEN
    USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "vlo" (mg_pa_kernel_labels ["vs"; "mm"; "pm"] o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    PADIC_EMBEDDING_OVER_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c:(mgk_qp#num) ring`; `hc:mgk_qp->mgk_qp#num`;
    `gc:mgk_qp#num->real`; `emb:A->mgk_qp#num`] THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["cac"; "calg"; "na"; "ball"; "emb"; "vdef"]) THEN
  USE_THEN "calg" (LABEL_TAC "cext" o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  USE_THEN "cac" (LABEL_TAC "cfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  (* the Galois group of c and the groups of the place *)
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c:(mgk_qp#num) ring)
     ((hc:mgk_qp->mgk_qp#num) o padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) hc`
  (LABEL_TAC "GcEq") THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    USE_THEN "cext" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC PADIC_NUMBER_FIELD THEN USE_THEN "pr" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(padic_integer_ring p,c:(mgk_qp#num) ring)
                ((hc:mgk_qp->mgk_qp#num) o padic_integer_inclusion p))
        ==> local_galois_to_global (k:A ring,c) (emb:A->mgk_qp#num) t IN
            group_carrier
             (decomposition_group(subfield_generated k {},k) I m)`
  (LABEL_TAC "l2gd") THENL
   [X_GEN_TAC `t:mgk_qp#num->mgk_qp#num` THEN
    USE_THEN "GcEq" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:(mgk_qp#num) ring`; `hc:mgk_qp->mgk_qp#num`;
                   `k:A ring`; `emb:A->mgk_qp#num`;
                   `t:mgk_qp#num->mgk_qp#num`; `m:A->bool`]
      LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `c:(mgk_qp#num) ring`; `hc:mgk_qp->mgk_qp#num`;
                 `gc:mgk_qp#num->real`; `emb:A->mgk_qp#num`]
    LOCAL_GALOIS_TO_GLOBAL_INERTIA_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "l2gi" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `c:(mgk_qp#num) ring`; `hc:mgk_qp->mgk_qp#num`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "uhom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o CONJUNCT1 o CONJUNCT2) THEN
  (* the comparison with the completion *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `c:(mgk_qp#num) ring`; `hc:mgk_qp->mgk_qp#num`;
                 `gc:mgk_qp#num->real`; `emb:A->mgk_qp#num`;
                 `s:B ring`; `hs:A->B`; `dl:B->(B#B->A)->bool`; `e:B->A`;
                 `i:B->B`] HOPF_PLACE_PADIC_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s':mgk_tp ring`; `hs':mgk_zp->mgk_tp`;
    `dl':mgk_tp->(mgk_tp#mgk_tp->mgk_zp)->bool`; `e':mgk_tp->mgk_zp`;
    `i':mgk_tp->mgk_tp`; `b:mgk_tp->bool`;
    `psi:(mgk_tp->mgk_qp#num)->(B->A)`] THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["hopf'"; "coc'"; "bfin"; "bbas"; "psiiso"; "equiv"; "cong"; "vals"]) THEN
  USE_THEN "hopf'" (LABEL_TAC "hs'h" o CONJUNCT1 o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ABBREV_TAC `u = (hc:mgk_qp->mgk_qp#num) o padic_integer_inclusion p` THEN
  ABBREV_TAC `rz = subring_generated (k:A ring) (rat_localized_at k p)` THEN
  ABBREV_TAC
   `Pk = hopf_point_group (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x:A. x))
          (dl,e,i)` THEN
  ABBREV_TAC
   `Pp = hopf_point_group
          (padic_integer_ring p,s':mgk_tp ring,c:(mgk_qp#num) ring)
          (hs':mgk_zp->mgk_tp,u:mgk_zp->mgk_qp#num) (dl',e',i')` THEN
  USE_THEN "psiiso" (mg_pa_kernel_labels ["psihom"; "psiimg"; "psiinj"] o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN `ring_homomorphism (rz:A ring,k) (\x:A. x)`
  (LABEL_TAC "rincl") THENL
   [EXPAND_TAC "rz" THEN REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s':mgk_tp ring`;
                 `c:(mgk_qp#num) ring`; `hs':mgk_zp->mgk_tp`;
                 `u:mgk_zp->mgk_qp#num`;
                 `dl':mgk_tp->(mgk_tp#mgk_tp->mgk_zp)->bool`;
                 `e':mgk_tp->mgk_zp`; `i':mgk_tp->mgk_tp`]
    HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `k:A ring`; `hs:A->B`;
                 `\x:A. x`; `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "pkcar" o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "ppcar" o CONJUNCT1) THEN
  (* the point of the base change over q *)
  SUBGOAL_THEN
   `?q':mgk_tp->mgk_qp#num.
        q' IN group_carrier (Pp:(mgk_tp->mgk_qp#num) group) /\
        (psi:(mgk_tp->mgk_qp#num)->(B->A)) q' = q`
  (X_CHOOSE_THEN `q':mgk_tp->mgk_qp#num`
    (CONJUNCTS_THEN2 (LABEL_TAC "q'c") (LABEL_TAC "q'q"))) THENL
   [USE_THEN "psiimg" MP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->A`) THEN
    USE_THEN "pkcar" (fun t1 -> USE_THEN "qpt" (fun t2 ->
      REWRITE_TAC[t1; t2])) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* all points of the base change are killed by p EXP n *)
  SUBGOAL_THEN
   `!y. y IN hopf_points (padic_integer_ring p,s':mgk_tp ring,
                          c:(mgk_qp#num) ring)
              (hs':mgk_zp->mgk_tp,u:mgk_zp->mgk_qp#num)
        ==> group_pow Pp y (p EXP n) = group_id Pp`
  (LABEL_TAC "tors'") THENL
   [USE_THEN "ppcar" (fun th -> REWRITE_TAC[GSYM th]) THEN
    X_GEN_TAC `y:mgk_tp->mgk_qp#num` THEN DISCH_TAC THEN
    USE_THEN "psiinj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
    USE_THEN "psihom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
                   MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
    USE_THEN "tors" MATCH_MP_TAC THEN
    USE_THEN "pkcar" (SUBST1_TAC o SYM) THEN
    USE_THEN "psiimg" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `Np = {y | y IN group_carrier (Pp:(mgk_tp->mgk_qp#num) group) /\
              (psi:(mgk_tp->mgk_qp#num)->(B->A)) y IN N}` THEN
  SUBGOAL_THEN
   `!y. y IN Np <=>
        y IN group_carrier (Pp:(mgk_tp->mgk_qp#num) group) /\
        (psi:(mgk_tp->mgk_qp#num)->(B->A)) y IN N`
  (LABEL_TAC "np") THENL
   [EXPAND_TAC "Np" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Np:(mgk_tp->mgk_qp#num)->bool) subgroup_of Pp`
  (LABEL_TAC "npsub") THENL
   [EXPAND_TAC "Np" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `Pk:(B->A) group` THEN
    USE_THEN "psihom" (fun t1 -> USE_THEN "nsub" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN group_carrier
                (galois_group(padic_integer_ring p,c:(mgk_qp#num) ring)
                  (u:mgk_zp->mgk_qp#num)) /\
          y IN Np
          ==> hopf_point_action (s':mgk_tp ring) t y IN Np`
  (LABEL_TAC "npst") THENL
   [MAP_EVERY X_GEN_TAC
     [`t:mgk_qp#num->mgk_qp#num`; `y:mgk_tp->mgk_qp#num`] THEN
    USE_THEN "np" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ppcar" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN
      USE_THEN "hs'h" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "equiv" (MP_TAC o SPECL
     [`t:mgk_qp#num->mgk_qp#num`; `y:mgk_tp->mgk_qp#num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "nst" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "l2gd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (s':mgk_tp ring)
        ==> (gc:mgk_qp#num->real)
             (ring_sub c ((q':mgk_tp->mgk_qp#num) x)
                         ((u:mgk_zp->mgk_qp#num) (e' x))) < &1`
  (LABEL_TAC "q'cong") THENL
   [USE_THEN "cong" MATCH_MP_TAC THEN
    USE_THEN "q'q" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ppcar" (SUBST1_TAC o SYM) THEN USE_THEN "q'c" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(padic_integer_ring p,c:(mgk_qp#num) ring)
                (u:mgk_zp->mgk_qp#num)) /\
        (!y. y IN ring_carrier c /\ (gc:mgk_qp#num->real) y <= &1
             ==> gc(ring_sub c (t y) y) < &1)
        ==> group_div Pp
             (hopf_point_action (s':mgk_tp ring) t
               (q':mgk_tp->mgk_qp#num)) q' IN Np`
  (LABEL_TAC "q'd") THENL
   [X_GEN_TAC `t:mgk_qp#num->mgk_qp#num` THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      USE_THEN "l2gi" (fun l -> LABEL_TAC "tin" (MATCH_MP l th))) THEN
    SUBGOAL_THEN
     `hopf_point_action (s':mgk_tp ring) (t:mgk_qp#num->mgk_qp#num)
        (q':mgk_tp->mgk_qp#num) IN group_carrier Pp`
    ASSUME_TAC THENL
     [USE_THEN "ppcar" SUBST1_TAC THEN MATCH_MP_TAC HOPF_POINT_ACTION THEN
      USE_THEN "hs'h" (fun th -> ASM_REWRITE_TAC[th]) THEN
      USE_THEN "ppcar" (SUBST1_TAC o SYM) THEN USE_THEN "q'c" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "np" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; USE_THEN "q'c" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "psihom" (MP_TAC o SPECL
     [`hopf_point_action (s':mgk_tp ring) (t:mgk_qp#num->mgk_qp#num)
         (q':mgk_tp->mgk_qp#num)`; `q':mgk_tp->mgk_qp#num`] o
     MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "q'c" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "equiv" (MP_TAC o SPECL
     [`t:mgk_qp#num->mgk_qp#num`; `q':mgk_tp->mgk_qp#num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ppcar" (SUBST1_TAC o SYM) THEN USE_THEN "q'c" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "q'q" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qd" MATCH_MP_TAC THEN USE_THEN "tin" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(mgk_qp#num) ring`; `hc:mgk_qp->mgk_qp#num`;
    `gc:mgk_qp#num->real`; `s':mgk_tp ring`; `hs':mgk_zp->mgk_tp`;
    `dl':mgk_tp->(mgk_tp#mgk_tp->mgk_zp)->bool`; `e':mgk_tp->mgk_zp`;
    `i':mgk_tp->mgk_tp`; `b:mgk_tp->bool`; `n:num`;
    `Np:(mgk_tp->mgk_qp#num)->bool`; `q':mgk_tp->mgk_qp#num`]
   HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL) THEN
  mg_pa_kernel_fold ["u"; "Pp"] THEN
  ANTS_TAC THENL
   [USE_THEN "pr" (fun t1 -> USE_THEN "p3" (fun t2 -> USE_THEN "cac"
     (fun t3 -> USE_THEN "calg" (fun t4 -> USE_THEN "na" (fun t5 ->
      USE_THEN "ball" (fun t6 -> USE_THEN "hopf'" (fun t7 -> USE_THEN "coc'"
       (fun t8 -> USE_THEN "bfin" (fun t9 -> USE_THEN "bbas" (fun t10 ->
        USE_THEN "npsub" (fun t11 -> USE_THEN "q'cong" (fun t12 ->
          REWRITE_TAC[t1; t2; t3; t4; t5; t6; t7; t8; t9; t10; t11;
                      t12])))))))))))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "tors'" ACCEPT_TAC;
      USE_THEN "npst" ACCEPT_TAC;
      USE_THEN "ppcar" (SUBST1_TAC o SYM) THEN USE_THEN "q'c" ACCEPT_TAC;
      USE_THEN "q'd" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "np" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "q'q" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Two small lemmas.                                                         *)
(* ========================================================================= *)

(* The inertia group lies in the decomposition group (no hypothesis on the   *)
(* ring b).                                                                  *)

let INERTIA_GROUP_SUBSET_DECOMPOSITION_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) b Q.
        group_carrier(inertia_group(k,l) h b Q) SUBSET
        group_carrier(decomposition_group(k,l) h Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[inertia_group] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
    REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]]);;

(* An endomorphism a of G goes over to an endomorphism of H along an         *)
(* isomorphism f, if b on H is given with f (a x) = b (f x).                 *)

let GROUP_ISOMORPHISM_TRANSPORT_ENDOMORPHISM = prove
 (`!(G:A group) (H:B group) f a b.
        group_isomorphism (G,H) f /\ group_homomorphism (G,G) a /\
        (!x. x IN group_carrier G ==> f(a x) = b(f x))
        ==> group_homomorphism (H,H) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "fh")
     (CONJUNCTS_THEN2 (LABEL_TAC "fi") (K ALL_TAC)))
   (CONJUNCTS_THEN2 (LABEL_TAC "ah") (LABEL_TAC "eq"))) THEN
  USE_THEN "fh" (LABEL_TAC "fmul" o last o CONJUNCTS o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  USE_THEN "ah" (LABEL_TAC "amul" o last o CONJUNCTS o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  USE_THEN "ah" (LABEL_TAC "acar" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  USE_THEN "fi" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "eq" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "acar" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A->A) x IN group_carrier G /\ a y IN group_carrier G /\
    group_mul G x y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "acar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "acar" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "fmul" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "eq" (MP_TAC o SPEC `group_mul G (x:A) y`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "eq" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "eq" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "amul" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "fmul" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE GENERAL STATEMENT. A group M with a finite flat model over Z_(p) (a   *)
(* group isomorphism f of the points of s in k onto M that carries the       *)
(* Galois action to act), killed by a power of p odd; a place (v,m) over p.  *)
(* For every finite index set: a tuple x of images of points congruent to    *)
(* the counit modulo m, whose displacements by the inertia group of the      *)
(* place lie in a subgroup N of the power of M that the decomposition group  *)
(* maps to itself, lies in N.                                                *)
(* ========================================================================= *)

let FLAT_MODEL_PLACE_INERTIA_QUOTIENT_TRIVIAL = prove
 (`!(k:A ring) p v m (s:B ring) hs dl e i (M:V group) f act n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
        hopf_algebra (subring_generated k (rat_localized_at k p),s) hs
                     (dl,e,i) /\
        hopf_cocommutative (subring_generated k (rat_localized_at k p),s)
                           hs dl /\
        finite_algebra (subring_generated k (rat_localized_at k p),s) hs /\
        flat_algebra (subring_generated k (rat_localized_at k p),s) hs /\
        group_isomorphism
         (hopf_point_group (subring_generated k (rat_localized_at k p),s,k)
            (hs,(\x. x)) (dl,e,i),M) f /\
        (!t q. t IN group_carrier
                     (galois_group
                       (subring_generated k (rat_localized_at k p),k)
                       (\x. x)) /\
               q IN hopf_points
                     (subring_generated k (rat_localized_at k p),s,k)
                     (hs,(\x. x))
               ==> f(hopf_point_action s t q) = act t (f q)) /\
        (!z. z IN group_carrier M ==> group_pow M z (p EXP n) = group_id M)
        ==> !(ix:X->bool).
              FINITE ix
              ==> !N x.
                    N subgroup_of product_group ix (\j. M) /\
                    (!t y. t IN group_carrier
                                 (decomposition_group
                                   (subfield_generated k {},k) I m) /\
                           y IN N
                           ==> RESTRICTION ix (\j. act t (y j)) IN N) /\
                    x IN group_carrier(product_group ix (\j. M)) /\
                    (!j. j IN ix
                         ==> x j IN
                             IMAGE f
                              {q | q IN hopf_points
                                         (subring_generated k
                                           (rat_localized_at k p),s,k)
                                         (hs,(\x. x)) /\
                                   !a. a IN ring_carrier s
                                       ==> ring_sub k (q a) (e a) IN m}) /\
                    (!t. t IN group_carrier
                               (inertia_group(subfield_generated k {},k) I
                                  (subring_generated k v) m)
                         ==> group_div (product_group ix (\j. M))
                               (RESTRICTION ix (\j. act t (x j))) x IN N)
                    ==> x IN N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["kac"; "ch0"; "gal"; "pr"; "p2"; "vlo"; "hopf"; "coc"; "fin"; "flat";
    "fiso"; "feq"; "tors"]) THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "vlo" (mg_pa_kernel_labels ["vs"; "mm"; "pm"] o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  USE_THEN "vs" (LABEL_TAC "vsub" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  USE_THEN "mm" (LABEL_TAC "mid" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  (* Z_(p) lies in v; the Galois group over Z_(p) is the whole group *)
  SUBGOAL_THEN `!x:A. x IN rat_localized_at k p ==> x IN v`
  (LABEL_TAC "zv") THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
      RAT_LOCALIZED_AT_PLACE) THEN
    ANTS_TAC THENL
     [USE_THEN "pr" (fun pr -> USE_THEN "vlo" (MP_TAC o
        GEN_REWRITE_RULE I
         [MATCH_MP (ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
            VALUATION_LIES_OVER_PRIME) pr])) THEN
      USE_THEN "ch0" (fun th -> SIMP_TAC[th]);
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INTER] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zsub" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ggeq") THEN
  USE_THEN "hopf" (LABEL_TAC "hsh" o CONJUNCT1 o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  USE_THEN "hopf" (LABEL_TAC "ehomr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebra_homomorphism] o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [hopf_algebra]) THEN
  ABBREV_TAC `zs = rat_localized_at (k:A ring) p` THEN
  ABBREV_TAC `rz = subring_generated (k:A ring) zs` THEN
  ABBREV_TAC
   `Pk = hopf_point_group (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x:A. x))
          (dl,e,i)` THEN
  ABBREV_TAC
   `Dg = group_carrier
          (decomposition_group(subfield_generated (k:A ring) {},k) I m)` THEN
  ABBREV_TAC
   `Jg = group_carrier
          (inertia_group(subfield_generated (k:A ring) {},k) I
             (subring_generated k v) m)` THEN
  ABBREV_TAC
   `Km = {q | q IN hopf_points (rz:A ring,s:B ring,k:A ring)
                    (hs:A->B,(\x:A. x)) /\
              !a. a IN ring_carrier s
                  ==> ring_sub k (q a) ((e:B->A) a) IN m}` THEN
  SUBGOAL_THEN
   `!q. q IN Km <=>
        q IN hopf_points (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x:A. x)) /\
        !a. a IN ring_carrier s ==> ring_sub k (q a) ((e:B->A) a) IN m`
  (LABEL_TAC "km") THENL
   [EXPAND_TAC "Km" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Dg <=>
        t IN group_carrier(galois_group(rz:A ring,k) (\x:A. x)) /\
        IMAGE t m = m`
  (LABEL_TAC "dg") THENL
   [EXPAND_TAC "Dg" THEN
    USE_THEN "ggeq" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:A->A. t IN Jg ==> t IN Dg` (LABEL_TAC "jd1") THENL
   [MAP_EVERY EXPAND_TAC ["Jg"; "Dg"] THEN REWRITE_TAC[GSYM SUBSET] THEN
    REWRITE_TAC[INERTIA_GROUP_SUBSET_DECOMPOSITION_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (rz:A ring) = zs` (LABEL_TAC "rcar") THENL
   [EXPAND_TAC "rz" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    USE_THEN "zsub" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rz:A ring,k) (\x:A. x)`
  (LABEL_TAC "rincl") THENL
   [EXPAND_TAC "rz" THEN REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier (rz:A ring) ==> x IN ring_carrier k`
  (LABEL_TAC "rzk") THENL
   [EXPAND_TAC "rz" THEN REWRITE_TAC[GSYM SUBSET] THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  (* the values of the points; the points congruent to the counit *)
  SUBGOAL_THEN
   `!q a. q IN hopf_points (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x. x)) /\
          a IN ring_carrier s
          ==> (q:B->A) a IN ring_carrier k`
  (LABEL_TAC "ptk") THENL
   [REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q a. q IN hopf_points (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x. x)) /\
          a IN ring_carrier s
          ==> (q:B->A) a IN v`
  (LABEL_TAC "vals") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
    EXISTS_TAC `k:A ring` THEN
    USE_THEN "vs" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
    MAP_EVERY EXISTS_TAC [`rz:A ring`; `\x:A. x`] THEN
    USE_THEN "rincl" (fun th -> REWRITE_TAC[th; IMAGE_ID]) THEN
    CONJ_TAC THENL
     [USE_THEN "vsub" (fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
      USE_THEN "rcar" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      USE_THEN "zv" ACCEPT_TAC;
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:A->B`] THEN
      USE_THEN "fin" (fun t1 -> USE_THEN "rincl" (fun t2 ->
        ASM_REWRITE_TAC[t1; t2])) THEN
      UNDISCH_TAC
       `(q:B->A) IN hopf_points (rz:A ring,s:B ring,k:A ring)
                     (hs:A->B,(\x. x))` THEN
      SIMP_TAC[IN_HOPF_POINTS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Km:(B->A)->bool) subgroup_of Pk` (LABEL_TAC "kmsub") THENL
   [MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `k:A ring`; `hs:A->B`;
                   `\x:A. x`; `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `v:A->bool`; `m:A->bool`]
      HOPF_POINTS_REDUCTION_SUBGROUP) THEN
    REWRITE_TAC[IMAGE_ID] THEN mg_pa_kernel_fold ["Pk"; "Km"] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "hopf" (fun t1 -> USE_THEN "rincl" (fun t2 -> USE_THEN "vsub"
     (fun t3 -> USE_THEN "mid" (fun t4 -> USE_THEN "rcar" (fun t5 ->
        REWRITE_TAC[t1; t2; t3; t4; t5]))))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN USE_THEN "zv" ACCEPT_TAC;
      USE_THEN "vals" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `k:A ring`; `hs:A->B`;
                 `\x:A. x`; `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  mg_pa_kernel_fold ["Pk"] THEN
  ANTS_TAC THENL
   [USE_THEN "hopf" (fun t1 -> USE_THEN "rincl" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pkcar" o CONJUNCT1) THEN
  USE_THEN "fiso" (mg_pa_kernel_labels ["fhom"; "fimg"; "finj"] o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `!x. x IN hopf_points (rz:A ring,s:B ring,k:A ring) (hs:A->B,(\x. x))
        ==> group_pow Pk x (p EXP n) = group_id Pk`
  (LABEL_TAC "torsk") THENL
   [USE_THEN "pkcar" (fun th -> REWRITE_TAC[GSYM th]) THEN
    X_GEN_TAC `y:B->A` THEN DISCH_TAC THEN
    USE_THEN "finj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID] THEN
    USE_THEN "fhom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
                   MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
    USE_THEN "tors" MATCH_MP_TAC THEN
    USE_THEN "fimg" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the five properties of the image of Km *)
  SUBGOAL_THEN `IMAGE (f:(B->A)->V) Km subgroup_of M` (LABEL_TAC "F1") THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `Pk:(B->A) group` THEN
    USE_THEN "fhom" (fun t1 -> USE_THEN "kmsub" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN Dg ==> group_homomorphism (M:V group,M) ((act:(A->A)->V->V) t)`
  (LABEL_TAC "F3") THENL
   [X_GEN_TAC `t:A->A` THEN
    USE_THEN "dg" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`Pk:(B->A) group`; `M:V group`; `f:(B->A)->V`;
      `hopf_point_action (s:B ring) (t:A->A):(B->A)->(B->A)`;
      `(act:(A->A)->V->V) t`] GROUP_ISOMORPHISM_TRANSPORT_ENDOMORPHISM) THEN
    USE_THEN "fiso" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`rz:A ring`; `s:B ring`; `k:A ring`; `hs:A->B`;
                     `\x:A. x`; `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                     `t:A->A`] HOPF_POINT_ACTION_AUTOMORPHISM) THEN
      mg_pa_kernel_fold ["Pk"] THEN
      ANTS_TAC THENL
       [USE_THEN "hopf" (fun t1 -> USE_THEN "rincl" (fun t2 ->
          ASM_REWRITE_TAC[t1; t2]));
        REWRITE_TAC[group_automorphism] THEN
        MATCH_ACCEPT_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      USE_THEN "pkcar" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `q:B->A` THEN DISCH_TAC THEN
      USE_THEN "feq" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN Dg /\ x IN IMAGE (f:(B->A)->V) Km
          ==> (act:(A->A)->V->V) t x IN IMAGE f Km`
  (LABEL_TAC "F4") THENL
   [X_GEN_TAC `t:A->A` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    USE_THEN "dg" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tgal") (LABEL_TAC "tm")) THEN
    X_GEN_TAC `q:B->A` THEN
    USE_THEN "km" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qp") (LABEL_TAC "qc")) THEN
    USE_THEN "feq" (MP_TAC o SPECL [`t:A->A`; `q:B->A`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "tgal" ACCEPT_TAC; USE_THEN "qp" ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "km" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN
      USE_THEN "hsh" (fun t1 -> USE_THEN "tgal" (fun t2 -> USE_THEN "qp"
       (fun t3 -> REWRITE_TAC[t1; t2; t3])));
      ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    USE_THEN "qc" (MP_TAC o SPEC `a:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "tgal" (STRIP_ASSUME_TAC o REWRITE_RULE[IN_GALOIS_GROUP]) THEN
    SUBGOAL_THEN `ring_homomorphism (k:A ring,k) (t:A->A)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(q:B->A) a IN ring_carrier k /\ (e:B->A) a IN ring_carrier (rz:A ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "ptk" MATCH_MP_TAC THEN
        USE_THEN "qp" (fun th -> ASM_REWRITE_TAC[th]);
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:B ring` THEN
        USE_THEN "ehomr" (fun th -> ASM_REWRITE_TAC[th])];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->A) a IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [USE_THEN "rzk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
    SUBGOAL_THEN
     `ring_sub k ((t:A->A) ((q:B->A) a)) ((e:B->A) a) =
      t (ring_sub k (q a) (e a))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
      ALL_TAC] THEN
    USE_THEN "tm" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N z. N subgroup_of (M:V group) /\ N SUBSET IMAGE (f:(B->A)->V) Km /\
          (!t y. t IN Dg /\ y IN N ==> (act:(A->A)->V->V) t y IN N) /\
          z IN IMAGE f Km /\
          (!t. t IN Jg ==> group_div M (act t z) z IN N)
          ==> z IN N`
  (LABEL_TAC "F5") THENL
   [MAP_EVERY X_GEN_TAC [`N:V->bool`; `z:V`] THEN
    DISCH_THEN(mg_pa_kernel_labels ["nsub"; "nk"; "nst"; "zk"; "zd"]) THEN
    USE_THEN "zk" MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:B->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "zq") MP_TAC)) THEN
    USE_THEN "km" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q0p") (LABEL_TAC "q0c")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `s:B ring`; `hs:A->B`;
      `dl:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `n:num`;
      `{y | y IN group_carrier (Pk:(B->A) group) /\ (f:(B->A)->V) y IN N}`;
      `q0:B->A`] HOPF_POINTS_PLACE_INERTIA_QUOTIENT_TRIVIAL) THEN
    mg_pa_kernel_fold ["zs"; "rz"; "Pk"; "Dg"; "Jg"] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "zq" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]] THEN
    USE_THEN "kac" (fun t1 -> USE_THEN "ch0" (fun t2 -> USE_THEN "gal"
     (fun t3 -> USE_THEN "pr" (fun t4 -> USE_THEN "p2" (fun t5 ->
      USE_THEN "vlo" (fun t6 -> USE_THEN "hopf" (fun t7 -> USE_THEN "coc"
       (fun t8 -> USE_THEN "fin" (fun t9 -> USE_THEN "flat" (fun t10 ->
        USE_THEN "torsk" (fun t11 -> USE_THEN "q0p" (fun t12 ->
         USE_THEN "q0c" (fun t13 ->
          REWRITE_TAC[t1; t2; t3; t4; t5; t6; t7; t8; t9; t10; t11; t12;
                      t13]))))))))))))) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `M:V group` THEN
      USE_THEN "fhom" (fun t1 -> USE_THEN "nsub" (fun t2 ->
        REWRITE_TAC[t1; t2]));
      MAP_EVERY X_GEN_TAC [`t:A->A`; `y:B->A`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "pkcar" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "dg" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOPF_POINT_ACTION THEN
        USE_THEN "hsh" (fun th -> ASM_REWRITE_TAC[th]);
        ALL_TAC] THEN
      USE_THEN "feq" (MP_TAC o SPECL [`t:A->A`; `y:B->A`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "nst" MATCH_MP_TAC THEN
      USE_THEN "dg" (fun th -> ASM_REWRITE_TAC[th]);
      X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:A->A) IN Dg` MP_TAC THENL
       [USE_THEN "jd1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "dg" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC] THEN
      SUBGOAL_THEN
       `hopf_point_action (s:B ring) (t:A->A) (q0:B->A) IN group_carrier Pk /\
        q0 IN group_carrier Pk`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "pkcar" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "q0p" (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC HOPF_POINT_ACTION THEN
        USE_THEN "hsh" (fun t1 -> USE_THEN "q0p" (fun t2 ->
          ASM_REWRITE_TAC[t1; t2]));
        ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "fhom" (MP_TAC o SPECL
       [`hopf_point_action (s:B ring) (t:A->A) (q0:B->A)`; `q0:B->A`] o
       MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "feq" (MP_TAC o SPECL [`t:A->A`; `q0:B->A`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "q0p" ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "zq" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "zd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC PRODUCT_GROUP_DISPLACEMENT_SUBGROUP THEN
  USE_THEN "F1" (fun t1 -> USE_THEN "F3" (fun t2 -> USE_THEN "F4"
   (fun t3 -> USE_THEN "F5" (fun t4 -> REWRITE_TAC[t1; t2; t3; t4])))) THEN
  REWRITE_TAC[SUBSET] THEN USE_THEN "jd1" ACCEPT_TAC);;

(* ========================================================================= *)
(* An algebraically closed field that is algebraic over the rationals is of  *)
(* characteristic 0 and Galois over its prime subfield, with the same Galois *)
(* group (the first step is the proof text of                                *)
(* ALGEBRAIC_EXTENSION_RATIONAL_PRIME_SUBFIELD of                            *)
(* FLT/modcurve_coeffsmul.ml).                                               *)
(* ========================================================================= *)

let RATIONAL_ALGEBRAIC_CLOSURE_PRIME_SUBFIELD = prove
 (`!(k:A ring) (h:real->A).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h
        ==> ring_char k = 0 /\
            galois_extension(subfield_generated k {},k) I /\
            galois_group(rational_field,k) h =
            galois_group(subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> algebraic_over(subfield_generated k {},k) I x`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension (rational_field,k) (h:real->A)` THEN
    REWRITE_TAC[algebraic_extension; field_extension] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ALGEBRAIC_OVER_RANGE] THEN
    ASM_SIMP_TAC[GSYM ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED;
                 FIELD_EXTENSION_REFL] THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    SUBGOAL_THEN
     `subfield_generated rational_field {} =
      rational_field`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
      REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension (rational_field,k) (h:real->A)` THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `algebraic_extension(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension; FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]]);;

(* ========================================================================= *)
(* THE KERNEL OF REDUCTION ON THE TORSION OF J_0(N). For p odd not dividing  *)
(* N and a place (v,m) of k over p there is a reduction map red with its     *)
(* laws such that for all n and d: a tuple x of d points of J_0(N)[p^n] with *)
(* red (x i) = 0 for all i, whose displacements by the inertia group of the  *)
(* place lie in a subgroup Nn of the d-fold product that the decomposition   *)
(* group at m maps to itself, lies in Nn. From the full torsion model        *)
(* (MG_ACL_FULL_MODEL) and FLAT_MODEL_PLACE_INERTIA_QUOTIENT_TRIVIAL: a      *)
(* point that red sends to 0                                                 *)
(* is congruent to the counit in the model.                                  *)
(* ========================================================================= *)

let MG_PA_KERNEL_INERTIA = prove
 (`!(k:B ring) (h:real->B) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p = 2) /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p
     ==> ?red.
           jzero_reduction_modl k h N p (v,m) red /\
           !n (d:num) Nn x.
             Nn subgroup_of
             product_group {i:num | i < d}
              (\i. subgroup_generated (jzero k h N)
                    {z | z IN group_carrier(jzero k h N) /\
                         group_pow (jzero k h N) z (p EXP n) =
                         group_id(jzero k h N)}) /\
             (!sg y. sg IN group_carrier
                          (decomposition_group(rational_field,k) h m) /\
                    y IN Nn
                    ==> RESTRICTION {i:num | i < d}
                         (\i. IMAGE (frag_extend
                                (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                              (y i)) IN Nn) /\
             x IN group_carrier
                   (product_group {i:num | i < d}
                     (\i. subgroup_generated (jzero k h N)
                           {z | z IN group_carrier(jzero k h N) /\
                                group_pow (jzero k h N) z (p EXP n) =
                                group_id(jzero k h N)})) /\
             (!i. i < d
                  ==> red (x i) =
                      group_id
                       (jzero_c (quotient_ring (subring_generated k v) m)
                                N)) /\
             (!sg. sg IN group_carrier
                        (inertia_group(rational_field,k) h
                           (subring_generated k v) m)
                  ==> group_div
                       (product_group {i:num | i < d}
                         (\i. subgroup_generated (jzero k h N)
                               {z | z IN group_carrier(jzero k h N) /\
                                    group_pow (jzero k h N) z (p EXP n) =
                                    group_id(jzero k h N)}))
                       (RESTRICTION {i:num | i < d}
                         (\i. IMAGE (frag_extend
                                (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                              (x i)))
                       x IN Nn)
             ==> x IN Nn`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    RATIONAL_ALGEBRAIC_CLOSURE_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL
   [USE_THEN "kac" (fun t1 -> USE_THEN "alg" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  DISCH_THEN(mg_pa_kernel_labels ["ch0"; "gal"; "ggq"]) THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `decomposition_group(rational_field,k:B ring) h m =
    decomposition_group(subfield_generated k {},k) I m /\
    inertia_group(rational_field,k) h (subring_generated k v) m =
    inertia_group(subfield_generated k {},k) I (subring_generated k v) m`
  (CONJUNCTS_THEN2 (LABEL_TAC "dgq") (LABEL_TAC "igq")) THENL
   [USE_THEN "ggq" (fun th ->
      REWRITE_TAC[decomposition_group; inertia_group; th]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`;
                `m:B->bool`] MG_ACL_FULL_MODEL) THEN
  ANTS_TAC THENL
   [USE_THEN "kac" (fun t1 -> USE_THEN "alg" (fun t2 -> USE_THEN "nz"
     (fun t3 -> USE_THEN "pr" (fun t4 -> USE_THEN "pn" (fun t5 ->
      USE_THEN "vlo" (fun t6 -> REWRITE_TAC[t1; t2; t3; t4; t5; t6]))))));
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "redl") (LABEL_TAC "mod"))) THEN
  USE_THEN "redl" (fun th -> EXISTS_TAC (rand(concl th))) THEN
  USE_THEN "redl" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels ["nsub"; "nst"; "xcar"; "xred"; "xd"]) THEN
  USE_THEN "mod" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(num->B) ring`; `hs:B->num->B`;
    `dl:(num->B)->((num->B)#(num->B)->B)->bool`; `e:(num->B)->B`;
    `i:(num->B)->num->B`] THEN
  GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["hopf"; "coc"; "fin"; "flat"; "fiso"; "feq"; "fred"]) THEN
  (* J_0(N)[p^n] is abelian and killed by p EXP n *)
  USE_THEN "kfld" (fun fld -> LABEL_TAC "jab"
   (MATCH_MP MODULE_IMP_ABELIAN_GROUP
     (ISPECL [`h:real->B`; `N:num`]
       (MATCH_MP MODULE_HECKE_MODULE_BAR fld)))) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier
              (subgroup_generated (jzero (k:B ring) (h:real->B) N)
                {z | z IN group_carrier(jzero k h N) /\
                     group_pow (jzero k h N) z (p EXP n) =
                     group_id(jzero k h N)})
        ==> group_pow
             (subgroup_generated (jzero k h N)
               {z | z IN group_carrier(jzero k h N) /\
                    group_pow (jzero k h N) z (p EXP n) =
                    group_id(jzero k h N)}) z (p EXP n) =
            group_id
             (subgroup_generated (jzero k h N)
               {z | z IN group_carrier(jzero k h N) /\
                    group_pow (jzero k h N) z (p EXP n) =
                    group_id(jzero k h N)})`
  (LABEL_TAC "tors") THENL
   [USE_THEN "jab" (fun th -> REWRITE_TAC
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
        (SPEC `p EXP n` (MATCH_MP SUBGROUP_OF_LOWER_ORDER_ALT th));
      GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
      IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Mn = subgroup_generated (jzero (k:B ring) (h:real->B) N)
          {z | z IN group_carrier(jzero k h N) /\
               group_pow (jzero k h N) z (p EXP n) =
               group_id(jzero k h N)}` THEN
  USE_THEN "dgq" (fun dq -> USE_THEN "nst" (LABEL_TAC "nst'" o
    REWRITE_RULE[dq])) THEN
  USE_THEN "igq" (fun iq -> USE_THEN "xd" (LABEL_TAC "xd'" o
    REWRITE_RULE[iq])) THEN
  USE_THEN "fiso" (LABEL_TAC "fimg" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  MP_TAC(ISPECL
   [`subring_generated (k:B ring) (rat_localized_at k p)`;
    `s:(num->B) ring`; `k:B ring`; `hs:B->num->B`; `\x:B. x`;
    `dl:(num->B)->((num->B)#(num->B)->B)->bool`; `e:(num->B)->B`;
    `i:(num->B)->num->B`] HOPF_POINT_GROUP) THEN
  ANTS_TAC THENL
   [USE_THEN "hopf" (fun th ->
      REWRITE_TAC[th; RING_HOMOMORPHISM_INCLUSION]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pkcar" o CONJUNCT1) THEN
  USE_THEN "fiso" (fun fi -> USE_THEN "feq" (fun fe ->
    let ftm = rand(concl fi) and mtm = rand(rand(rator(concl fi))) in
    let sgv = fst(dest_forall(concl fe)) in
    let acttm =
      mk_abs(sgv,rator(rhs(snd(dest_imp(snd(strip_forall(concl fe))))))) in
    MP_TAC(ISPECL
     [`k:B ring`; `p:num`; `v:B->bool`; `m:B->bool`; `s:(num->B) ring`;
      `hs:B->num->B`; `dl:(num->B)->((num->B)#(num->B)->B)->bool`;
      `e:(num->B)->B`; `i:(num->B)->num->B`; mtm; ftm; acttm; `n:num`]
     (INST_TYPE [`:num`,`:X`]
       FLAT_MODEL_PLACE_INERTIA_QUOTIENT_TRIVIAL)))) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "kac" (fun t1 -> USE_THEN "ch0" (fun t2 -> USE_THEN "gal"
     (fun t3 -> USE_THEN "pr" (fun t4 -> USE_THEN "p2" (fun t5 ->
      USE_THEN "vlo" (fun t6 -> USE_THEN "hopf" (fun t7 -> USE_THEN "coc"
       (fun t8 -> USE_THEN "fin" (fun t9 -> USE_THEN "flat" (fun t10 ->
        USE_THEN "fiso" (fun t11 -> USE_THEN "tors" (fun t12 ->
          REWRITE_TAC[t1; t2; t3; t4; t5; t6; t7; t8; t9; t10; t11;
                      t12])))))))))))) THEN
    USE_THEN "feq" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{i:num | i < d}`) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  USE_THEN "nsub" (fun t1 -> USE_THEN "xcar" (fun t2 ->
    DISCH_THEN(MP_TAC o SPECL [lhand(concl t1); lhand(concl t2)]))) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  USE_THEN "nsub" (fun t1 -> USE_THEN "nst'" (fun t2 -> USE_THEN "xcar"
   (fun t3 -> USE_THEN "xd'" (fun t4 -> REWRITE_TAC[t1; t2; t3; t4])))) THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "xred" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "rj")] THEN
  USE_THEN "xcar" (MP_TAC o SPEC `j:num` o CONJUNCT2 o
    REWRITE_RULE[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "fimg" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(num->B)->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "xq") (LABEL_TAC "qc"))) THEN
  EXISTS_TAC `q:(num->B)->B` THEN
  SUBGOAL_THEN
   `(q:(num->B)->B) IN
    hopf_points (subring_generated k (rat_localized_at k p),
                 s:(num->B) ring,k:B ring) (hs:B->num->B,(\x. x))`
  (LABEL_TAC "qp") THENL
   [USE_THEN "pkcar" (SUBST1_TAC o SYM) THEN USE_THEN "qc" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "xq" (fun t1 -> USE_THEN "qp" (fun t2 -> REWRITE_TAC[t1; t2])) THEN
  USE_THEN "fred" MATCH_MP_TAC THEN
  USE_THEN "qp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xq" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "rj" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the flag.        *)
(* ------------------------------------------------------------------------- *)

do_list remove_type_abbrev ["mgk_zp"; "mgk_qp"; "mgk_tp"];;
the_interface := mg_pa_kernel_saved_interface;;
type_invention_error := mg_pa_kernel_saved_tie;;
