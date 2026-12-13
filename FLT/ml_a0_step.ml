(* ========================================================================= *)
(* Modularity lifting, Ihara's lemma in group form: the step from level N q  *)
(* to level N q^2 at EVERY prime q for modules without elements of order 2.  *)
(*                                                                           *)
(* ML_IHARA_STEP_SQUARE_GEN. q a prime not dividing N, l0 a prime not        *)
(* dividing N q, (V,e) a module without elements of order 2, x and z' in     *)
(* H1(Gamma_0(N q),V) with i_1 x + i_q z' = 0 in H1(Gamma_0(N q^2),V): then  *)
(* there is w in H1(Gamma_0(N),V) such that z' - i_1 w and x + i_q w are     *)
(* Eisenstein at l0. The conclusion is that of                               *)
(* COHCARRIER_EXISTS_IS_EIS_OF_I_DEG_ADD_EQ_ZERO (FLT/cohdegeis.ml: q        *)
(* >= 5, V without q-torsion, two hypotheses on SL2(Z/q)), whose proof is    *)
(* the model of this file.                                                   *)
(*                                                                           *)
(* The file rests on three theorems of the tree:                             *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_CENTRAL_EXTENSION_POW2               *)
(*   (Library/sl2_prime_power_extensions.ml): in a central extension of      *)
(*   SL2(Z/q) the elements of the kernel that lie in the derived subgroup    *)
(*   have order dividing 2^k, with k depending on q only;                    *)
(*   SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PERFECT                              *)
(*   (Library/central_extensions.ml): for a prime q >= 5 the group           *)
(*   SL2(Z/q) is perfect;                                                    *)
(*   ML_IHARA_CONGRUENCE_CLASS_IS_EIS (FLT/ml_a0_hecke.ml): a class          *)
(*   of level L that vanishes on Gamma_0(L) INTER Gamma(M) is Eisenstein     *)
(*   at every prime not dividing L.                                          *)
(*                                                                           *)
(* Route. On Gamma_0(N q^2) the hypothesis says x(y) z'(y') = 1 with y' =    *)
(* (y11, q y12; y21 / q, y22). So z' on Gamma_0(N q) and the inverse of x o  *)
(* cohcarrier_conj_upper q on the conjugate group agree on kn = Gamma(q)     *)
(* INTER Gamma_0(N), and z' is invariant on kn under conjugation by          *)
(* Gamma_0(N), which the two groups generate (ML_A0S_STAB). kn is the kernel *)
(* of the reduction red of Gamma_0(N) onto SL2(Z/q).                         *)
(*                                                                           *)
(* (1) ML_A0S_CENTRAL_KERNEL_DERIVED: z' is trivial on kn INTER              *)
(* [Gamma_0(N),Gamma_0(N)]: the quotient of Gamma_0(N) by the kernel k0 of   *)
(* z' on kn is a central extension of SL2(Z/q) with kernel kn / k0, so the   *)
(* 2^k-th power of such an element is in k0, and V has no element of order   *)
(* 2.                                                                        *)
(* (2) ML_A0S_SL2_MOD_PRIME_COMPLEMENT: a subgroup bp of SL2(Z/q), made of   *)
(* images of unipotent matrices, with SL2(Z/q) = bp [SL2(Z/q),SL2(Z/q)] and  *)
(* b^2 = 1 on bp INTER [SL2(Z/q),SL2(Z/q)]: bp = 1 for q >= 5, the image of  *)
(* Gamma_1(q) for q = 2, 3 (ML_A0S_SL2_INTEGER_EPIMORPHIC_IMAGE_COVER, from  *)
(* SL2_INTEGER_HOMOMORPHISM_TRIVIAL of Library/central_extensions.ml; the    *)
(* quaternion subgroup of SL2(Z/3)).                                         *)
(* (3) ML_A0S_EXTENSION_OVER_EPIMORPHISM: z' on the preimage g1 of bp is     *)
(* trivial on g1 INTER [Gamma_0(N),Gamma_0(N)] and Gamma_0(N) = g1           *)
(* [Gamma_0(N),Gamma_0(N)], so z' on g1 extends to a homomorphism w of       *)
(* Gamma_0(N) (ML_A0S_HOMOMORPHISM_EXTENSION); w = z' on kn.                 *)
(* (4) The two differences vanish on Gamma_0(N q) INTER Gamma(q^2)           *)
(* (ML_A0S_SQUARE_LEVEL_MEM), so they are Eisenstein at l0 by                *)
(* ML_IHARA_CONGRUENCE_CLASS_IS_EIS at the level N q with M = q^2.           *)
(*                                                                           *)
(* One abstract extension lemma serves q >= 5 and q = 2, 3; the quotient     *)
(* group is used only in (1).                                                *)
(*                                                                           *)
(* Sections: the general lemmas (groups; SL2(Z) and SL2(Z/q)); copies of     *)
(* thirteen lemmas on the congruence subgroups and the                       *)
(* carriers H1 that are local to a proof in FLT/cohdegeis.ml (that file      *)
(* is not loaded here); the step itself. No new constant.                    *)
(*                                                                           *)
(* Loading: the three needs lines below in this order                        *)
(* (Library/linear_groups_mod_3.ml for the quaternion subgroup of SL2(Z/3)); *)
(* the file pins its numeral priorities and restores the interface and the   *)
(* flag type_invention_error at its end.                                     *)
(* ========================================================================= *)

let ml_a0_step_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/sl2_prime_power_extensions.ml";;
type_invention_error := false;;
needs "FLT/ml_a0_hecke.ml";;
type_invention_error := false;;
needs "Library/linear_groups_mod_3.ml";;
needs "FLT/cohcarrier_base.ml";;
type_invention_error := true;;

let ml_a0_step_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas on groups and on SL2(Z), SL2(Z/q).                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a group without elements of order 2 an element whose 2^n-th power is   *)
(* the identity is the identity.                                             *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_GROUP_POW_2_EXP_EQ_ID = prove
 (`!(G:A group).
        (!a. a IN group_carrier G /\ group_pow G a 2 = group_id G
             ==> a = group_id G)
        ==> !n a. a IN group_carrier G /\
                  group_pow G a (2 EXP n) = group_id G
                  ==> a = group_id G`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[EXP] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[GROUP_POW_1]; ALL_TAC] THEN
  UNDISCH_TAC
   `!a:A. a IN group_carrier G /\ group_pow G a 2 = group_id G
          ==> a = group_id G` THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* Extension of a homomorphism from a subgroup h to the whole group: if n is *)
(* a normal subgroup with G = h n and f is trivial on the intersection of h  *)
(* and n, then f'(a b) = f(a) (a in h, b in n) is a homomorphism of G that   *)
(* extends f and is trivial on n. The target need not be abelian.            *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_HOMOMORPHISM_EXTENSION = prove
 (`!(G:A group) (M:B group) h n (f:A->B).
        h subgroup_of G /\ n normal_subgroup_of G /\
        group_homomorphism (subgroup_generated G h,M) f /\
        (!x. x IN h /\ x IN n ==> f x = group_id M) /\
        (!x. x IN group_carrier G ==> ?a. a IN h /\ group_div G x a IN n)
        ==> ?f'. group_homomorphism (G,M) f' /\
                 (!x. x IN h ==> f' x = f x) /\
                 (!x. x IN n ==> f' x = group_id M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["hsub"; "nnor"; "fhom"; "triv"; "cover"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(n:A->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!x:A. x IN n ==> x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> !x:A. x IN s ==> x IN t`) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN h ==> (f:A->B) x IN group_carrier M) /\
    (!x y. x IN h /\ y IN h
           ==> f(group_mul G x y) = group_mul M (f x) (f y)) /\
    (!x. x IN h ==> f(group_inv G x) = group_inv M (f x)) /\
    f(group_id G) = group_id M`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "fhom" MP_TAC THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN h /\ b IN h
            ==> (f:A->B)(group_div G a b) = group_div M (f a) (f b)`
  (LABEL_TAC "fdiv") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x a b:A. x IN group_carrier G /\ a IN h /\ b IN h /\
              group_div G x a IN n /\ group_div G x b IN n
              ==> (f:A->B) a = f b`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "triv" (MP_TAC o SPEC `group_div G (a:A) b`) THEN
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div G (a:A) b =
      group_mul G (group_inv G (group_div G x a)) (group_div G x b)`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x:A. a IN group_carrier G /\ x IN n
            ==> group_mul G a (group_mul G x (group_inv G a)) IN n`
  (LABEL_TAC "conj") THENL
   [MP_TAC(ISPECL [`G:A group`; `n:A->bool`] NORMAL_SUBGROUP_CONJUGATION) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cover" MP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `rp:A->A` THEN DISCH_THEN(LABEL_TAC "rep") THEN
  SUBGOAL_THEN
   `!x a:A. x IN group_carrier G /\ a IN h /\ group_div G x a IN n
            ==> (f:A->B) (rp x) = f a`
  (LABEL_TAC "sel") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "key" MATCH_MP_TAC THEN
    EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "key" (K ALL_TAC) THEN
  EXISTS_TAC `\x:A. (f:A->B)(rp x)` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(rp:A->A) x IN h /\ rp y IN h /\
      group_div G x (rp x) IN n /\ group_div G y (rp y) IN n`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(rp:A->A) x IN group_carrier G /\ rp y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(f:A->B)(group_mul G ((rp:A->A) x) (rp y))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "sel" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; IN_SUBGROUP_MUL] THEN
    SUBGOAL_THEN
     `group_div G (group_mul G x y) (group_mul G (rp x) (rp y)):A =
      group_mul G (group_div G x (rp x))
       (group_mul G (rp x)
         (group_mul G (group_div G y (rp y)) (group_inv G (rp x))))`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "conj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN USE_THEN "sel" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL; IN_SUBGROUP_ID];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(f:A->B)(group_id G)` THEN CONJ_TAC THENL
     [USE_THEN "sel" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; group_div; GROUP_INV_ID; GROUP_MUL_RID];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The invariant character on the derived subgroup. Let red : G -> Q be an   *)
(* epimorphism with kernel kn and z a homomorphism of kn into a group        *)
(* without elements of order 2 with z(s k s^-1) = z(k) for s in G. If in     *)
(* every central extension of Q (on the type of the cosets of G) the         *)
(* elements of the kernel that lie in the derived subgroup have order        *)
(* dividing 2^n, then z is trivial on kn INTER derived_subgroup G.           *)
(* Proof: k0 = the kernel of z is normal in G, and G / k0 is a central       *)
(* extension of Q with kernel kn / k0; so k^(2^n) is in k0 for k in kn INTER *)
(* derived_subgroup G, hence z(k)^(2^n) = 1 and z(k) = 1.                    *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_CENTRAL_KERNEL_DERIVED = prove
 (`!(G:A group) (Q:C group) (red:A->C) (M:B group) (z:A->B).
        group_epimorphism (G,Q) red /\
        (!a. a IN group_carrier M /\ group_pow M a 2 = group_id M
             ==> a = group_id M) /\
        group_homomorphism
         (subgroup_generated G (group_kernel (G,Q) red),M) z /\
        (!s k. s IN group_carrier G /\ k IN group_kernel (G,Q) red
               ==> z(group_mul G (group_mul G s k) (group_inv G s)) = z k) /\
        (?n. !(xg:(A->bool)group) f c.
                group_epimorphism (xg,Q) f /\
                group_kernel (xg,Q) f SUBSET
                group_centralizer xg (group_carrier xg) /\
                c IN group_kernel (xg,Q) f /\ c IN derived_subgroup xg
                ==> group_pow xg c (2 EXP n) = group_id xg)
        ==> !k. k IN group_kernel (G,Q) red /\ k IN derived_subgroup G
                ==> z k = group_id M`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `kn = group_kernel (G:A group,Q:C group) red` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["epi"; "no2"; "zhom"; "inv"; "pow2"] (CONJUNCTS th))) THEN
  REMOVE_THEN "pow2" (X_CHOOSE_THEN `n:num` (LABEL_TAC "pow2")) THEN
  SUBGOAL_THEN `group_homomorphism (G:A group,Q:C group) red` ASSUME_TAC THENL
   [USE_THEN "epi"
     (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(kn:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "kn" THEN MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kn:A->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:A. k IN kn ==> k IN group_carrier G /\ (red:A->C) k = group_id Q`
  ASSUME_TAC THENL
   [EXPAND_TAC "kn" THEN SIMP_TAC[group_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:A m. k IN kn ==> (z:A->B) (group_pow G k m) = group_pow M (z k) m`
  (LABEL_TAC "zpow") THENL
   [USE_THEN "zhom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_POW_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k. k IN kn ==> (z:A->B) k IN group_carrier M) /\
    (!k1 k2. k1 IN kn /\ k2 IN kn
             ==> z(group_mul G k1 k2) = group_mul M (z k1) (z k2)) /\
    (!k. k IN kn ==> z(group_inv G k) = group_inv M (z k)) /\
    z(group_id G) = group_id M`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "zhom" MP_TAC THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s k:A. s IN group_carrier G /\ k IN kn
            ==> group_mul G (group_mul G s k) (group_inv G s) IN kn`
  (LABEL_TAC "kconj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `kn:A->bool`] NORMAL_SUBGROUP_CONJUGATION) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_conjugation] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k:A`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
    ALL_TAC] THEN
  ABBREV_TAC `k0 = {k:A | k IN kn /\ (z:A->B) k = group_id M}` THEN
  SUBGOAL_THEN
   `(!k:A. k IN k0 ==> k IN kn /\ (z:A->B) k = group_id M) /\
    (!k:A. k IN kn /\ (z:A->B) k = group_id M ==> k IN k0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "k0e") (LABEL_TAC "k0i")) THENL
   [EXPAND_TAC "k0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(k0:A->bool) subgroup_of G` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "k0i" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_ID];
      X_GEN_TAC `k:A` THEN DISCH_TAC THEN USE_THEN "k0i" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_INV_ID];
      MAP_EVERY X_GEN_TAC [`k1:A`; `k2:A`] THEN STRIP_TAC THEN
      USE_THEN "k0i" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; GROUP_MUL_LID; GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k0:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE;
                    group_conjugation] THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(k:A) IN kn /\ (z:A->B) k = group_id M /\ k IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G s (group_mul G k (group_inv G s)):A =
      group_mul G (group_mul G s k) (group_inv G s)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC] THEN
    USE_THEN "k0i" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k0:A->bool) SUBSET kn` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `Q:C group`; `k0:A->bool`; `red:A->C`]
        QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:(A->bool)->C`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "phred"))) THEN
  SUBGOAL_THEN
   `(!c. c IN group_carrier (quotient_group (G:A group) k0)
         ==> ?x. x IN group_carrier G /\ c = right_coset G k0 x) /\
    (!x. x IN group_carrier G
         ==> right_coset G k0 x IN group_carrier (quotient_group G k0))`
  (CONJUNCTS_THEN2 (LABEL_TAC "rep") (LABEL_TAC "cosin")) THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (quotient_group G k0,Q:C group) (ph:(A->bool)->C) SUBSET
    group_centralizer (quotient_group (G:A group) k0)
                      (group_carrier (quotient_group G k0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_kernel; group_centralizer; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?x:A. x IN group_carrier G /\ c = right_coset G k0 x`
     (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
    THENL [USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?y:A. y IN group_carrier G /\ d = right_coset G k0 y`
     (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
    THENL [USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(red:A->C) x = group_id Q` ASSUME_TAC THENL
     [USE_THEN "phred" (fun th -> SUBST1_TAC(SYM(MATCH_MP th
        (ASSUME `(x:A) IN group_carrier G`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN kn` ASSUME_TAC THENL
     [EXPAND_TAC "kn" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RIGHT_COSET_EQ; GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_div G (group_mul G x y) (group_mul G y x):A =
      group_mul G x
       (group_mul G (group_mul G y (group_inv G x)) (group_inv G y))`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    USE_THEN "k0i" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  X_GEN_TAC `k:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(k:A) IN group_carrier G /\ (red:A->C) k = group_id Q`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "pow2" (MP_TAC o SPECL
   [`quotient_group (G:A group) k0`; `ph:(A->bool)->C`;
    `right_coset G k0 (k:A)`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`G:A group`; `quotient_group (G:A group) k0`;
        `right_coset (G:A group) k0`] DERIVED_SUBGROUP_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_POW; QUOTIENT_GROUP_ID;
               RIGHT_COSET_EQ_SUBGROUP; GROUP_POW] THEN
  DISCH_THEN(fun th -> USE_THEN "k0e" (fun e ->
    MP_TAC(CONJUNCT2(MATCH_MP e th)))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `M:B group` ML_A0S_GROUP_POW_2_EXP_EQ_ID) THEN
  ANTS_TAC THENL [USE_THEN "no2" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction of a homomorphism of a subgroup to a smaller subgroup (the    *)
(* local lemmas MCE_HOM_MONO, MCE_HOM_RESTRICT of FLT/cohdegeis.ml).         *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_HOM_MONO = prove
 (`!G (M:B group) s t (f:A->B).
       s subgroup_of G /\ t subgroup_of G /\ s SUBSET t /\
       group_homomorphism(subgroup_generated G t,M) f
       ==> group_homomorphism(subgroup_generated G s,M) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated G s =
    subgroup_generated (subgroup_generated G t) (s:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED]]);;

let ML_A0S_HOM_RESTRICT = prove
 (`!G (M:B group) s t u (f:A->B).
       s subgroup_of G /\ t subgroup_of G /\ u subgroup_of G /\
       s SUBSET t /\ s SUBSET u /\
       group_homomorphism(subgroup_generated G t,M) f
       ==> group_homomorphism(subgroup_generated (subgroup_generated G u) s,M)
           f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated G u) s =
    subgroup_generated (subgroup_generated G t) (s:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* THE EXTENSION LEMMA. red : G -> Q an epimorphism, bp a subgroup of Q, g1  *)
(* its preimage, z a homomorphism of g1 into a group without elements of     *)
(* order 2 that is invariant under conjugation by G on the kernel of red.    *)
(* If Q = bp [Q,Q], the elements of bp INTER [Q,Q] have square 1, and the    *)
(* hypothesis on the central extensions of Q holds (as in the lemma before), *)
(* then z extends to a homomorphism of G. Proof: z is trivial on the kernel  *)
(* INTER [G,G] by the lemma before; for x in g1 INTER [G,G] the square of x  *)
(* is in the kernel INTER [G,G], so z(x)^2 = 1 and z(x) = 1; and G = g1      *)
(* [G,G]; so ML_A0S_HOMOMORPHISM_EXTENSION applies with n = [G,G].           *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_EXTENSION_OVER_EPIMORPHISM = prove
 (`!(G:A group) (Q:C group) (red:A->C) (M:B group) (bp:C->bool) (z:A->B).
        group_epimorphism (G,Q) red /\ bp subgroup_of Q /\
        (!a. a IN group_carrier M /\ group_pow M a 2 = group_id M
             ==> a = group_id M) /\
        group_homomorphism
         (subgroup_generated G {x | x IN group_carrier G /\ red x IN bp},M)
         z /\
        (!s k. s IN group_carrier G /\ k IN group_kernel (G,Q) red
               ==> z(group_mul G (group_mul G s k) (group_inv G s)) = z k) /\
        (!x. x IN group_carrier Q
             ==> ?b. b IN bp /\ group_div Q x b IN derived_subgroup Q) /\
        (!b. b IN bp /\ b IN derived_subgroup Q
             ==> group_pow Q b 2 = group_id Q) /\
        (?n. !(xg:(A->bool)group) f c.
                group_epimorphism (xg,Q) f /\
                group_kernel (xg,Q) f SUBSET
                group_centralizer xg (group_carrier xg) /\
                c IN group_kernel (xg,Q) f /\ c IN derived_subgroup xg
                ==> group_pow xg c (2 EXP n) = group_id xg)
        ==> ?w. group_homomorphism (G,M) w /\
                !x. x IN group_carrier G /\ red x IN bp ==> w x = z x`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `g1 = {x:A | x IN group_carrier G /\ (red:A->C) x IN bp}` THEN
  ABBREV_TAC `kn = group_kernel (G:A group,Q:C group) red` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["epi"; "bpsub"; "no2"; "zhom"; "inv"; "cover"; "exp2"; "pow2"]
           (CONJUNCTS th))) THEN
  SUBGOAL_THEN `group_homomorphism (G:A group,Q:C group) red` ASSUME_TAC THENL
   [USE_THEN "epi"
     (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[group_epimorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(g1:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "g1" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `Q:C group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN g1 ==> x IN group_carrier G /\ (red:A->C) x IN bp) /\
    (!x:A. x IN group_carrier G /\ (red:A->C) x IN bp ==> x IN g1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "g1e") (LABEL_TAC "g1i")) THENL
   [EXPAND_TAC "g1" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN g1 ==> (z:A->B) x IN group_carrier M) /\
    (!x y. x IN g1 /\ y IN g1
           ==> z(group_mul G x y) = group_mul M (z x) (z y))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "zhom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN g1
          ==> (z:A->B) (group_pow G x 2) = group_mul M (z x) (z x)`
  (LABEL_TAC "zsq") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kn:A->bool) subgroup_of G /\ kn SUBSET g1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "kn" THEN MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN EXPAND_TAC "kn" THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "g1i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `Q:C group`; `red:A->C`; `M:B group`; `z:A->B`]
        ML_A0S_CENTRAL_KERNEL_DERIVED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ML_A0S_HOM_MONO THEN EXISTS_TAC `g1:A->bool` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "ker")] THEN
  SUBGOAL_THEN
   `!x:A. x IN g1 /\ x IN derived_subgroup G ==> (z:A->B) x = group_id M`
  (LABEL_TAC "van") THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ (red:A->C) x IN bp`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(red:A->C) x IN derived_subgroup Q` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `Q:C group`; `red:A->C`]
        DERIVED_SUBGROUP_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "no2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW_2] THEN
    SUBGOAL_THEN
     `group_mul M ((z:A->B) x) (z x) = z (group_pow G x 2)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "zsq" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ker" MATCH_MP_TAC THEN CONJ_TAC THENL
     [EXPAND_TAC "kn" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_POW] THEN
      MP_TAC(ISPECL [`G:A group`; `Q:C group`; `red:A->C`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC IN_SUBGROUP_POW THEN
      ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> ?a. a IN g1 /\ group_div G x a IN derived_subgroup G`
  (LABEL_TAC "gcov") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(red:A->C) x IN group_carrier Q` ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G:A group,Q:C group) red` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "cover" (fun th ->
      X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC
       (MATCH_MP th (ASSUME `(red:A->C) x IN group_carrier Q`))) THEN
    SUBGOAL_THEN `(b:C) IN group_carrier Q` ASSUME_TAC THENL
     [USE_THEN "bpsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?d:A. d IN derived_subgroup G /\
            (red:A->C) d = group_div Q (red x) b`
    (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`G:A group`; `Q:C group`; `red:A->C`]
        DERIVED_SUBGROUP_EPIMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `group_div Q ((red:A->C) x) b` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:A) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPEC `G:A group` SUBGROUP_DERIVED_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `group_mul G (group_inv G d) (x:A)` THEN
    SUBGOAL_THEN `(red:A->C) (group_mul G (group_inv G d) x) = b`
    ASSUME_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G:A group,Q:C group) red` THEN
      REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV] THEN GROUP_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "g1i" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      SUBGOAL_THEN
       `group_div G x (group_mul G (group_inv G d) x):A = d`
      SUBST1_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `M:B group`; `g1:A->bool`;
                 `derived_subgroup (G:A group)`; `z:A->B`]
        ML_A0S_HOMOMORPHISM_EXTENSION) THEN
  ASM_REWRITE_TAC[NORMAL_SUBGROUP_DERIVED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wz") (K ALL_TAC)))) THEN
  EXISTS_TAC `w:A->B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  USE_THEN "wz" MATCH_MP_TAC THEN USE_THEN "g1i" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An epimorphic image H of SL2(Z) is the product of its derived subgroup    *)
(* and any subgroup s that contains the image of sl2_t = (1 1; 0 1): the     *)
(* quotient of the abelianization of H by the image of s receives a          *)
(* homomorphism of SL2(Z) that kills sl2_t, and such a homomorphism is       *)
(* trivial (SL2_INTEGER_HOMOMORPHISM_TRIVIAL of the file                     *)
(* Library/central_extensions.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_SL2_INTEGER_EPIMORPHIC_IMAGE_COVER = prove
 (`!(H:A group) (f:int^2^2->A) s.
        group_epimorphism (special_linear_group integer_ring,H) f /\
        s subgroup_of H /\ f sl2_t IN s
        ==> !x. x IN group_carrier H
                ==> ?b. b IN s /\ group_div H x b IN derived_subgroup H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  ABBREV_TAC `p = right_coset (H:A group) (derived_subgroup H)` THEN
  ABBREV_TAC `ab = quotient_group (H:A group) (derived_subgroup H)` THEN
  SUBGOAL_THEN
   `group_homomorphism (H:A group,ab:(A->bool)group) p /\ abelian_group ab`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "ab"] THEN
    SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; NORMAL_SUBGROUP_DERIVED_SUBGROUP;
             ABELIAN_QUOTIENT_GROUP_DERIVED_SUBGROUP; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier H ==> (p:A->A->bool) x IN group_carrier ab`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> free_in `p:A->A->bool` (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC `cs = IMAGE (p:A->A->bool) s` THEN
  SUBGOAL_THEN `(cs:(A->bool)->bool) subgroup_of ab` ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `H:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cs:(A->bool)->bool) normal_subgroup_of ab` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:A->A->bool) (f sl2_t) IN cs` ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A->bool. c IN cs ==> c IN group_carrier ab`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> !x:A->bool. x IN s ==> x IN t`) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_group (ab:(A->bool)group) cs`;
    `right_coset (ab:(A->bool)group) cs o (p:A->A->bool) o
     (f:int^2^2->A)`]
   SL2_INTEGER_HOMOMORPHISM_TRIVIAL) THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `ab:(A->bool)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `H:A group` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    DISCH_THEN(LABEL_TAC "triv")] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?y. y IN group_carrier(special_linear_group integer_ring) /\
        (f:int^2^2->A) y = x`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x:A) IN IMAGE (f:int^2^2->A)
                (group_carrier(special_linear_group integer_ring))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "triv" (MP_TAC o SPEC `y:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
  EXPAND_TAC "cs" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:A) IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:A) IN s` THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (b:A) IN s ==> b IN t`) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC `(p:A->A->bool) x = p b` THEN EXPAND_TAC "p" THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RIGHT_COSET_EQ THEN
  ASM_REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Powers of the image of a unipotent matrix in SL2(Z/q).                    *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_SL2_INTEGER_MOD_UNIPOTENT_POW = prove
 (`!q (t:int) n.
        group_pow (special_linear_group(integer_mod_ring q))
          (ring_matrix_map (ring_of_int (integer_mod_ring q))
            (ring_mat2 (&1) t (&0) (&1))) n =
        ring_matrix_map (ring_of_int (integer_mod_ring q))
          (ring_mat2 (&1) (&n * t) (&0) (&1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `q:num` GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_mat2 (&1) t (&0) (&1):int^2^2`; `n:num`]) THEN
  REWRITE_TAC[SL2_INTEGER_ELEMENTARY; SL2_INTEGER_UNIPOTENT_POW] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* q = 2: the image of a unipotent matrix in SL2(Z/2) has square 1.          *)
(* q = 3: the derived subgroup of SL2(Z/3) lies in the quaternion subgroup   *)
(* (which is normal with a quotient of order 3), and the image of a          *)
(* unipotent matrix lies in the quaternion subgroup only if it is 1.         *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_SL2_MOD_2_UNIPOTENT_SQUARE = prove
 (`!t:int. group_pow (special_linear_group(integer_mod_ring 2))
             (ring_matrix_map (ring_of_int (integer_mod_ring 2))
               (ring_mat2 (&1) t (&0) (&1))) 2 =
           group_id (special_linear_group(integer_mod_ring 2))`,
  GEN_TAC THEN
  REWRITE_TAC[ML_A0S_SL2_INTEGER_MOD_UNIPOTENT_POW; SPECIAL_LINEAR_GROUP;
              RING_MATRIX_1_MAT2; RING_MATRIX_MAP_MAT2;
              INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ; INT_REM_ZERO] THEN
  REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE);;

let ML_A0S_SL2_MOD_3_DERIVED_SUBGROUP = prove
 (`derived_subgroup(special_linear_group(integer_mod_ring 3):(int^2^2)group)
   SUBSET
   {x:int^2^2 | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
                group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                group_id (special_linear_group(integer_mod_ring 3))}`,
  ABBREV_TAC
   `q3 = special_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
  ABBREV_TAC
   `q8 = {x:int^2^2 | x IN group_carrier q3 /\
                      group_pow q3 x 4 = group_id q3}` THEN
  SUBGOAL_THEN
   `(q8:(int^2^2)->bool) subgroup_of q3 /\ q8 HAS_SIZE 8 /\
    group_carrier(q3:(int^2^2)group) HAS_SIZE 24`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["q8"; "q3"] THEN
    REWRITE_TAC[SL2_MOD_3_QUATERNION_SUBGROUP; SL2_MOD_3_QUATERNION_HAS_SIZE;
                HAS_SIZE_LINEAR_GROUPS_2_MOD_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q8:(int^2^2)->bool) normal_subgroup_of q3` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:int^2^2` THEN DISCH_TAC THEN EXPAND_TAC "q8" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION] THEN
    MP_TAC(ISPECL [`q3:(int^2^2)group`; `a:int^2^2`]
      GROUP_HOMOMORPHISM_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:int^2^2`; `4`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(quotient_group (q3:(int^2^2)group) q8)`
  MP_TAC THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    SUBGOAL_THEN
     `group_carrier(quotient_group (q3:(int^2^2)group) q8) HAS_SIZE 3`
    MP_TAC THENL [ALL_TAC; SIMP_TAC[HAS_SIZE; PRIME_3]] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_QUOTIENT_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    MP_TAC(ISPECL [`q3:(int^2^2)group`; `q8:(int^2^2)->bool`]
      LAGRANGE_THEOREM_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP
     (ARITH_RULE `c * 8 = 24 ==> c = 3`));
    ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP_DERIVED_SUBGROUP]]);;

let ML_A0S_SL2_MOD_3_UNIPOTENT_SQUARE = prove
 (`!t:int. ring_matrix_map (ring_of_int (integer_mod_ring 3))
             (ring_mat2 (&1) t (&0) (&1)) IN
           derived_subgroup(special_linear_group(integer_mod_ring 3))
           ==> group_pow (special_linear_group(integer_mod_ring 3))
                 (ring_matrix_map (ring_of_int (integer_mod_ring 3))
                   (ring_mat2 (&1) t (&0) (&1))) 2 =
               group_id (special_linear_group(integer_mod_ring 3))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] ML_A0S_SL2_MOD_3_DERIVED_SUBGROUP)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ML_A0S_SL2_INTEGER_MOD_UNIPOTENT_POW; SPECIAL_LINEAR_GROUP;
              RING_MATRIX_1_MAT2; RING_MATRIX_MAP_MAT2;
              INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ; INT_REM_ZERO] THEN
  REWRITE_TAC[INT_REM_EQ_0; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  EXISTS_TAC `&2 * d - &2 * t:int` THEN POP_ASSUM MP_TAC THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For every prime q there is a subgroup bp of SL2(Z/q), made of images of   *)
(* unipotent matrices, with SL2(Z/q) = bp [SL2(Z/q),SL2(Z/q)] and b^2 = 1    *)
(* for b in bp INTER [SL2(Z/q),SL2(Z/q)]: bp = 1 for q >= 5, where SL2(Z/q)  *)
(* is perfect (SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PERFECT, Library/          *)
(* central_extensions.ml), and bp = the image of Gamma_1(q) for q = 2, 3.    *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_SL2_MOD_PRIME_COMPLEMENT = prove
 (`!q. prime q
       ==> ?bp. bp subgroup_of special_linear_group(integer_mod_ring q) /\
                (!b:int^2^2.
                    b IN bp
                    ==> ?t:int. b = ring_matrix_map
                                     (ring_of_int (integer_mod_ring q))
                                     (ring_mat2 (&1) t (&0) (&1))) /\
                (!x. x IN group_carrier
                           (special_linear_group(integer_mod_ring q))
                     ==> ?b. b IN bp /\
                             group_div
                              (special_linear_group(integer_mod_ring q)) x b
                             IN derived_subgroup
                                 (special_linear_group(integer_mod_ring q))) /\
                (!b. b IN bp /\
                     b IN derived_subgroup
                           (special_linear_group(integer_mod_ring q))
                     ==> group_pow
                          (special_linear_group(integer_mod_ring q)) b 2 =
                         group_id
                          (special_linear_group(integer_mod_ring q)))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `Q = special_linear_group(integer_mod_ring q):(int^2^2)group` THEN
  ABBREV_TAC
   `red = ring_matrix_map (ring_of_int (integer_mod_ring q)):
          int^2^2->int^2^2` THEN
  ASM_CASES_TAC `5 <= q` THENL
   [EXISTS_TAC `{group_id (Q:(int^2^2)group)}` THEN
    REWRITE_TAC[TRIVIAL_SUBGROUP_OF; IN_SING] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `b:int^2^2` THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `&0:int` THEN MAP_EVERY EXPAND_TAC ["Q"; "red"] THEN
      REWRITE_TAC[GSYM(CONJUNCT1 SPECIAL_LINEAR_GROUP_INTEGER_MAT2)] THEN
      MP_TAC(SPEC `q:num`
        GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
      SIMP_TAC[group_epimorphism; group_homomorphism];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      EXISTS_TAC `group_id (Q:(int^2^2)group)` THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID] THEN
      MP_TAC(SPEC `q:num` SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_PERFECT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `b:int^2^2` THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[GROUP_POW_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `q = 2 \/ q = 3` ASSUME_TAC THENL
   [UNDISCH_TAC `prime q` THEN
    SUBGOAL_THEN `q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4` MP_TAC THENL
     [UNDISCH_TAC `~(5 <= q)` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[PRIME_0; PRIME_1; ARITH_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_epimorphism
     (special_linear_group integer_ring:(int^2^2)group,Q:(int^2^2)group)
     (red:int^2^2->int^2^2)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "red"] THEN
    REWRITE_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN congruence_subgroup_1 q
                ==> ?t:int. (red:int^2^2->int^2^2) y =
                            red (ring_mat2 (&1) t (&0) (&1))`
  (LABEL_TAC "unip") THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `y:int^2^2`]
      IN_CONGRUENCE_SUBGROUP_1_UNIPOTENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `prime q` THEN
      MESON_TAC[PRIME_0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN EXISTS_TAC `&j:int` THEN
    MATCH_MP_TAC SL2_INTEGER_REDUCTION_EQ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int^2^2)group`; `q:num`] THEN
    ASM_REWRITE_TAC[SL2_INTEGER_ELEMENTARY] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "red"] THEN
      REWRITE_TAC[principal_congruence_subgroup];
      UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_1 q` THEN
      SIMP_TAC[congruence_subgroup_1; IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `bq = IMAGE (red:int^2^2->int^2^2) (congruence_subgroup_1 q)` THEN
  SUBGOAL_THEN `(bq:int^2^2->bool) subgroup_of Q` ASSUME_TAC THENL
   [EXPAND_TAC "bq" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `special_linear_group integer_ring:(int^2^2)group` THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(red:int^2^2->int^2^2) sl2_t IN bq` ASSUME_TAC THENL
   [EXPAND_TAC "bq" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[sl2_t; IN_CONGRUENCE_SUBGROUP_1_MAT2; INT_CONG_REFL;
                INT_DIVIDES_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `bq:int^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "bq" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    USE_THEN "unip" ACCEPT_TAC;
    MATCH_MP_TAC ML_A0S_SL2_INTEGER_EPIMORPHIC_IMAGE_COVER THEN
    EXISTS_TAC `red:int^2^2->int^2^2` THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "bq" THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "unip" (fun th -> X_CHOOSE_THEN `t:int` SUBST1_TAC
      (MATCH_MP th (ASSUME `(y:int^2^2) IN congruence_subgroup_1 q`))) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["Q"; "red"] THEN
    REWRITE_TAC[ML_A0S_SL2_MOD_2_UNIPOTENT_SQUARE;
                ML_A0S_SL2_MOD_3_UNIPOTENT_SQUARE]]);;

(* ========================================================================= *)
(* THE CONGRUENCE SUBGROUPS. The lemmas of this section are copies of the    *)
(* local lemmas MCE_* of FLT/cohdegeis.ml (the names MCE_X became            *)
(* ML_A0S_X; the variables V, g, K became M, s, h and the level M became L;  *)
(* no change of the proofs): the reduction modulo q on Gamma_0(N) with its   *)
(* kernel, the generation of Gamma_0(N) by Gamma_0(N q) and its conjugate,   *)
(* the invariance of a character of Gamma_0(N q) on Gamma(q) INTER           *)
(* Gamma_0(N) under conjugation by Gamma_0(N), the two conjugations, the     *)
(* carriers H1.                                                              *)
(* ========================================================================= *)

let ML_A0S_REDQ_GAMMA0_SURJ = prove
 (`!N q. coprime(N,q)
         ==> IMAGE (ring_matrix_map (ring_of_int (integer_mod_ring q)))
                   (congruence_subgroup_0 N) =
             group_carrier(special_linear_group(integer_mod_ring q):
                           (int^2^2)group)`,
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[num_coprime]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(SPEC `q:num` GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD)
       THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o
        REWRITE_RULE[group_epimorphism]) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_PREIMAGE] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:int. x rem &q = x /\ (y == x) (mod &q) ==> x = y rem &q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[INT_REM_EQ] THEN ASM_MESON_TAC[INT_CONG_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
      IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2;
              IN_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&N:int`; `&q:int`; `&1:int`; `a:int`]
         INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(ISPECL [`&N:int`; `&q:int`; `&0:int`; `b:int`]
         INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(ISPECL [`&N:int`; `&q:int`; `&0:int`; `c:int`]
         INT_CHINESE_REMAINDER_USUAL) THEN
  MP_TAC(ISPECL [`&N:int`; `&q:int`; `&1:int`; `d:int`]
         INT_CHINESE_REMAINDER_USUAL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d1:int` THEN STRIP_TAC THEN X_GEN_TAC `c1:int` THEN STRIP_TAC
      THEN
  X_GEN_TAC `b1:int` THEN STRIP_TAC THEN X_GEN_TAC `a1:int` THEN STRIP_TAC
      THEN
  MP_TAC(ISPECL [`&N * &q:int`; `a1:int`; `b1:int`; `c1:int`; `d1:int`]
         INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC INT_CONG_CHINESE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a1 b1 c1 d1 n:int.
          (a1 == &1) (mod n) /\ (b1 == &0) (mod n) /\
          (c1 == &0) (mod n) /\ (d1 == &1) (mod n)
          ==> (a1 * d1 - b1 * c1 == &1) (mod n)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_CONG_TRANS THEN
      EXISTS_TAC `a * d - b * c:int` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_CONG_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC INT_CONG_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a2:int`; `b2:int`; `c2:int`; `d2:int`] THEN
  STRIP_TAC THEN EXISTS_TAC `ring_mat2 a2 b2 c2 d2:int^2^2` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MATRIX_MAP_MAT2;
                  INTEGER_MOD_RING_OF_INT; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SMT_TAC[INTEGER_RULE
   `!x y z n m:int. (x == y) (mod (m * n)) /\ (y == z) (mod n)
                    ==> (x == z) (mod n)`;
                INTEGER_RULE
   `!x y n m:int. (x == y) (mod (n * m)) /\ (y == &0) (mod n)
                  ==> n divides x`]);;

let ML_A0S_REDQ_GAMMA0 = prove
 (`!N q. coprime(N,q)
         ==> group_epimorphism
              (subgroup_generated
                 (special_linear_group integer_ring:(int^2^2)group)
                 (congruence_subgroup_0 N),
               special_linear_group(integer_mod_ring q))
              (ring_matrix_map (ring_of_int (integer_mod_ring q))) /\
             group_kernel
              (subgroup_generated
                 (special_linear_group integer_ring:(int^2^2)group)
                 (congruence_subgroup_0 N),
               special_linear_group(integer_mod_ring q))
              (ring_matrix_map (ring_of_int (integer_mod_ring q))) =
             principal_congruence_subgroup q INTER congruence_subgroup_0 N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (special_linear_group integer_ring:(int^2^2)group)
      (congruence_subgroup_0 N)) = congruence_subgroup_0 N`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN
       ASM_SIMP_TAC[ML_A0S_REDQ_GAMMA0_SURJ] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    MESON_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
              group_epimorphism];
    ASM_REWRITE_TAC[group_kernel; principal_congruence_subgroup] THEN
    MP_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of] THEN SET_TAC[]]);;

let ML_A0S_GPRIN_LE = prove
 (`!N q. coprime(N,q)
         ==> principal_congruence_subgroup q INTER congruence_subgroup_0 N
             SUBSET congruence_subgroup_0 (N * q) /\
             principal_congruence_subgroup q INTER congruence_subgroup_0 N
             SUBSET cohcarrier_gamma0_upper q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_coprime] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_INTER;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!n q c:int. coprime(n,q) /\ n divides c /\ q divides c
                ==> (n * q) divides c`) THEN
  ASM_REWRITE_TAC[]);;

let ML_A0S_GLOW_GUP_STEP = prove
 (`!N q a b c d.
     prime q /\ ~(q divides N) /\ a * d - b * c:int = &1 /\ (&N:int) divides
         c /\
     ~((&q:int) divides a)
     ==> ?u l2. u IN cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N
         /\
                l2 IN congruence_subgroup_0 (N * q) /\
                ring_mat2 a b c d =
                group_mul (special_linear_group integer_ring) u l2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(&q:int,&N) /\ coprime(&q:int,a)` STRIP_ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME; GSYM num_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:int. (&q:int) divides (t * &N * a + c)` STRIP_ASSUME_TAC
      THENL
   [MAP_EVERY UNDISCH_TAC [`coprime(&q:int,&N)`; `coprime(&q:int,a)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (&1) (&0) (--(t * &N)) (&1):int^2^2`;
    `ring_mat2 a b (t * &N * a + c) (t * &N * b + d):int^2^2`] THEN
  REWRITE_TAC[IN_INTER; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    CONV_TAC INTEGER_RULE;
    INT_ARITH_TAC;
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
    MAP_EVERY UNDISCH_TAC
     [`coprime(&q:int,&N)`; `(&N:int) divides c`;
      `(&q:int) divides (t * &N * a + c)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC(MESON[]
     `a:int = a' /\ b:int = b' /\ c:int = c' /\ d:int = d'
      ==> ring_mat2 a b c d:int^2^2 = ring_mat2 a' b' c' d'`) THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING]);;

let ML_A0S_GLOW_GUP = prove
 (`!N q s.
     prime q /\ ~(q divides N) /\ s IN congruence_subgroup_0 N
     ==> ?l1 u l2. l1 IN congruence_subgroup_0 (N * q) /\
                   u IN cohcarrier_gamma0_upper q INTER congruence_subgroup_0
                       N /\
                   l2 IN congruence_subgroup_0 (N * q) /\
                   s = group_mul (special_linear_group integer_ring) l1
                        (group_mul (special_linear_group integer_ring) u l2)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(&q:int) divides a` THENL
   [SUBGOAL_THEN `~((&q:int) divides c)` ASSUME_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `(&q:int) divides &1` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(&q:int) divides a`; `(&q:int) divides c`;
          `a * d - b * c:int = &1`] THEN
        CONV_TAC INTEGER_RULE;
        REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
        ASM_MESON_TAC[PRIME_1]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `a + c:int`; `b + d:int`; `c:int`;
                  `d:int`] ML_A0S_GLOW_GUP_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INT_RING;
        ASM_MESON_TAC[INTEGER_RULE
         `!q a c:int. q divides a /\ q divides (a + c) ==> q divides c`]];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:int^2^2`; `l2:int^2^2`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mat2 (&1) (--(&1)) (&0) (&1):int^2^2`; `u:int^2^2`;
      `l2:int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `a:int = a' /\ b:int = b' /\ c:int = c' /\ d:int = d'
      ==> ring_mat2 a b c d:int^2^2 = ring_mat2 a' b' c' d'`) THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING;
    MP_TAC(SPECL [`N:num`; `q:num`; `a:int`; `b:int`; `c:int`; `d:int`]
      ML_A0S_GLOW_GUP_STEP) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:int^2^2`; `l2:int^2^2`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(special_linear_group integer_ring):int^2^2`; `u:int^2^2`;
      `l2:int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `a:int = a' /\ b:int = b' /\ c:int = c' /\ d:int = d'
      ==> ring_mat2 a b c d:int^2^2 = ring_mat2 a' b' c' d'`) THEN
    REPEAT CONJ_TAC THEN CONV_TAC INT_RING]);;

let ML_A0S_CONJ_INV = prove
 (`!(G:A group) (M:B group) h x s k.
     abelian_group M /\ h subgroup_of G /\
     group_homomorphism(subgroup_generated G h,M) x /\ s IN h /\ k IN h
     ==> x(group_mul G (group_mul G s k) (group_inv G s)) = x k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `group_mul M (x(s:A)) (x k) = group_mul M (x k) (x s):B`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group];
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                 GROUP_INV]]);;

let ML_A0S_GPRIN_CONJ = prove
 (`!N q s k.
     s IN congruence_subgroup_0 N /\
     k IN principal_congruence_subgroup q INTER congruence_subgroup_0 N
     ==> group_mul (special_linear_group integer_ring)
          (group_mul (special_linear_group integer_ring) s k)
          (group_inv (special_linear_group integer_ring) s)
         IN principal_congruence_subgroup q INTER congruence_subgroup_0 N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `q:num` PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `k:int^2^2`) THEN
    ASM_REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV];
    ASM_SIMP_TAC[]]);;

let ML_A0S_STAB = prove
 (`!N q (M:B group) x y.
     prime q /\ ~(q divides N) /\ abelian_group M /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (N * q)),M) x /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N),M) y /\
     (!k. k IN principal_congruence_subgroup q INTER congruence_subgroup_0 N
          ==> x k = y k)
     ==> !s. s IN congruence_subgroup_0 N
             ==> !k. k IN principal_congruence_subgroup q INTER
                 congruence_subgroup_0 N
               ==> x(group_mul (special_linear_group integer_ring) (group_mul
                   (special_linear_group integer_ring) s k)
                      (group_inv (special_linear_group integer_ring) s)):B =
                          x k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                 CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] ML_A0S_GPRIN_LE) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    REWRITE_TAC[SUBSET] THEN STRIP_TAC] THEN
  MP_TAC(SPEC `N:num` CONGRUENCE_SUBGROUP_0) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN congruence_subgroup_0 (N * q) ==> s IN congruence_subgroup_0 N`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                GSYM INT_OF_NUM_MUL] THEN
    MESON_TAC[INTEGER_RULE `!n q c:int. (n * q) divides c ==> n divides c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN congruence_subgroup_0 (N * q) ==> !k. k IN
       principal_congruence_subgroup q INTER congruence_subgroup_0 N
            ==> x(group_mul (special_linear_group integer_ring) (group_mul
                (special_linear_group integer_ring) s k)
                   (group_inv (special_linear_group integer_ring) s)):B = x k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ML_A0S_CONJ_INV THEN
    MAP_EVERY EXISTS_TAC [`M:B group`; `congruence_subgroup_0 (N * q)`] THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N
        ==> !k. k IN principal_congruence_subgroup q INTER
            congruence_subgroup_0 N
            ==> x(group_mul (special_linear_group integer_ring) (group_mul
                (special_linear_group integer_ring) s k)
                   (group_inv (special_linear_group integer_ring) s)):B = x k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) s k)
       (group_inv (special_linear_group integer_ring) s) IN
      principal_congruence_subgroup q INTER congruence_subgroup_0 N`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ML_A0S_GPRIN_CONJ THEN ASM_MESON_TAC[IN_INTER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ML_A0S_CONJ_INV THEN
    MAP_EVERY EXISTS_TAC
     [`M:B group`; `cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N`]
         THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g1 g2. g1 IN congruence_subgroup_0 N /\ g2 IN congruence_subgroup_0 N /\
            (!k. k IN principal_congruence_subgroup q INTER
                congruence_subgroup_0 N
                  ==> x(group_mul (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring) g1 k)
                         (group_inv (special_linear_group integer_ring)
g1)):B = x k) /\ (!k. k IN principal_congruence_subgroup q INTER
    congruence_subgroup_0 N
                  ==> x(group_mul (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring) g2 k)
                         (group_inv (special_linear_group integer_ring)
                             g2)):B = x k)
            ==> !k. k IN principal_congruence_subgroup q INTER
                congruence_subgroup_0 N
                  ==> x(group_mul (special_linear_group integer_ring)
(group_mul (special_linear_group integer_ring) (group_mul
    (special_linear_group integer_ring) g1 g2) k)
                         (group_inv (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) g1 g2))):B = x k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:int^2^2` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `k IN congruence_subgroup_0 N` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) (g1:int^2^2) g2) k)
       (group_inv (special_linear_group integer_ring)
         (group_mul (special_linear_group integer_ring) g1 g2)) =
      group_mul (special_linear_group integer_ring)
       (group_mul (special_linear_group integer_ring) g1
         (group_mul (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) g2 k)
           (group_inv (special_linear_group integer_ring) g2)))
       (group_inv (special_linear_group integer_ring) g1)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[ML_A0S_GPRIN_CONJ]];
    ALL_TAC] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `s:int^2^2`] ML_A0S_GLOW_GUP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l1:int^2^2`; `u:int^2^2`; `l2:int^2^2`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[IN_INTER];
    ASM_SMT_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[IN_INTER]]);;

let ML_A0S_CU_HOM = prove
 (`!N q. ~(q = 0)
     ==> group_homomorphism
          (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N),
           subgroup_generated (special_linear_group integer_ring)
             (congruence_subgroup_0 (N * q)))
          (cohcarrier_conj_upper q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `congruence_subgroup_0 (N * q) SUBSET congruence_subgroup_0 N`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MESON_TAC[INTEGER_RULE `!n q c:int. (n * q) divides c ==> n divides c`];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP
   (ISPEC `special_linear_group integer_ring:(int^2^2)group`
     SUBGROUP_GENERATED_IDEMPOT)) THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                   `q:num`] COHCARRIER_CONJ_UPPER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; CARRIER_SUBGROUP_OF] THEN
    REWRITE_TAC[INTER_COMM];
    ALL_TAC] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_OF_INTER;
           COHCARRIER_GAMMA0_UPPER_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              COHCARRIER_CONJ_UPPER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_THEN `e:int`
      SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&N divides (c:int)` THEN REWRITE_TAC[int_divides] THEN
  STRIP_TAC THEN EXISTS_TAC `x:int` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC);;

let ML_A0S_CU_MEM = prove
 (`!N q k. prime q /\ ~(q divides N) /\
           k IN principal_congruence_subgroup q INTER congruence_subgroup_0 N
           ==> cohcarrier_conj_upper q k IN congruence_subgroup_0 (N * q * q)
               /\
               cohcarrier_conj_upper q k IN congruence_subgroup_0 (N * q) /\
               cohcarrier_conj_lower q (cohcarrier_conj_upper q k) = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(N:num,q)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(&q:int = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_OF_NUM_EQ; PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] ML_A0S_GPRIN_LE) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `k:int^2^2`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [UNDISCH_TAC `k IN cohcarrier_gamma0_upper q` THEN
    UNDISCH_TAC `k IN congruence_subgroup_0 (N * q)` THEN
    SPEC_TAC(`k:int^2^2`,`k:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                IN_COHCARRIER_GAMMA0_UPPER_MAT2;
                COHCARRIER_CONJ_UPPER_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `e:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
    ASM_SIMP_TAC[INT_DIV_MUL] THEN
    REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC COHCARRIER_CONJ_LOWER_CONJ_UPPER THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `k IN cohcarrier_gamma0_upper q` THEN
    SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM]]);;

let ML_A0S_H1_DIV_APPLY = prove
 (`!(r:R ring) (M:B group) (e:R->B->B) L f1 f2 s.
     module r (M,e) /\
     f1 IN group_carrier(FST(cohcarrier_h1 L
            (group_carrier(unit_group(integer_mod_ring L))) (M,e))) /\
     f2 IN group_carrier(FST(cohcarrier_h1 L
            (group_carrier(unit_group(integer_mod_ring L))) (M,e))) /\
     s IN congruence_subgroup_0 L
     ==> group_div (FST(cohcarrier_h1 L
            (group_carrier(unit_group(integer_mod_ring L))) (M,e))) f1 f2 s =
         group_div M (f1 s) (f2 s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier(FST(cohcarrier_h1 L
            (group_carrier(unit_group(integer_mod_ring L)))
            (M:B group,e:R->B->B)))
        ==> (h:int^2^2->B) s IN group_carrier M`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `L:num`;
      `group_carrier(unit_group(integer_mod_ring L))`;
      `(M:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM; COHCARRIER_GAMMA_H_TOP; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h1 h2. group_mul (FST(cohcarrier_h1 L
              (group_carrier(unit_group(integer_mod_ring L)))
              (M:B group,e:R->B->B))) h1 h2 s =
            group_mul M ((h1:int^2^2->B) s) (h2 s)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COHCARRIER_H1_OPS; RESTRICTION; COHCARRIER_GAMMA_H_TOP];
    ALL_TAC] THEN
  ABBREV_TAC `f3 = group_inv (FST(cohcarrier_h1 L
              (group_carrier(unit_group(integer_mod_ring L)))
              (M:B group,e:R->B->B))) f2` THEN
  SUBGOAL_THEN
   `f3 IN group_carrier(FST(cohcarrier_h1 L
            (group_carrier(unit_group(integer_mod_ring L)))
            (M:B group,e:R->B->B))) /\
    group_mul M ((f2:int^2^2->B) s) (f3 s) = group_id M`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f3" THEN ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(ISPECL [`FST(cohcarrier_h1 L
              (group_carrier(unit_group(integer_mod_ring L)))
              (M:B group,e:R->B->B))`; `f2:int^2^2->B`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `s:int^2^2`) THEN
    ASM_REWRITE_TAC[COHCARRIER_H1_OPS; RESTRICTION; COHCARRIER_GAMMA_H_TOP]
        THEN
    TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_div] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN `(f2:int^2^2->B) s IN group_carrier M /\
                (f3:int^2^2->B) s IN group_carrier M` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_LINV_EQ; GROUP_RINV_EQ]);;

let ML_A0S_CL_MEM = prove
 (`!N q s. ~(q = 0) /\ s IN congruence_subgroup_0 (N * q)
           ==> cohcarrier_conj_lower q s IN
               cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N /\
               cohcarrier_conj_upper q (cohcarrier_conj_lower q s) = s /\
               (cohcarrier_conj_lower q s)$2$2 = s$2$2 /\
               cohcarrier_conj_lower 1 s = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&q:int = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_CONJ_LOWER_1; I_THM] THEN
  UNDISCH_TAC `s IN congruence_subgroup_0 (N * q)` THEN
  SPEC_TAC(`s:int^2^2`,`s:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_INTER; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_LOWER_MAT2;
              COHCARRIER_CONJ_UPPER_MAT2; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o REWRITE_RULE[int_divides])) THEN
  SUBGOAL_THEN `(&N * &q) * t:int = &q * (&N * t)` SUBST_ALL_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN TRY ASM_INT_ARITH_TAC THEN CONV_TAC INTEGER_RULE);;

let ML_A0S_H1_CARRIER_TOP = prove
 (`!(r:R ring) (M:B group) (e:R->B->B).
     module r (M,e)
     ==> !L (f:int^2^2->B).
           f IN group_carrier(FST(cohcarrier_h1 L
                  (group_carrier(unit_group(integer_mod_ring L))) (M,e))) <=>
           f IN EXTENSIONAL (congruence_subgroup_0 L) /\
           group_homomorphism
            (subgroup_generated (special_linear_group integer_ring)
              (congruence_subgroup_0 L),M) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`;
    `group_carrier(unit_group(integer_mod_ring L))`;
    `(M:B group,e:R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; COHCARRIER_GAMMA_H_TOP]);;

(* ========================================================================= *)
(* THE STEP FROM LEVEL N q TO LEVEL N q^2 (new text).                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of Gamma_0(N) that is unipotent modulo q lies in Gamma_0(N q); *)
(* the preimage in Gamma_0(N) of a subgroup of SL2(Z/q) is a subgroup; and   *)
(* for y in Gamma_0(N q) INTER Gamma(q^2) both y and its conjugate           *)
(* (y11, q y12; y21 / q, y22) lie in Gamma(q) INTER Gamma_0(N), and y lies   *)
(* in Gamma_0(N q^2).                                                        *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_UNIPOTENT_PREIMAGE = prove
 (`!N q (x:int^2^2) (t:int).
        coprime(N,q) /\ x IN congruence_subgroup_0 N /\
        ring_matrix_map (ring_of_int (integer_mod_ring q)) x =
        ring_matrix_map (ring_of_int (integer_mod_ring q))
          (ring_mat2 (&1) t (&0) (&1))
        ==> x IN congruence_subgroup_0 (N * q)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `t:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MATRIX_MAP_MAT2;
              INTEGER_MOD_RING_OF_INT; RING_MAT2_EQ; INT_REM_EQ;
              num_coprime; GSYM INT_OF_NUM_MUL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[INTEGER_RULE
   `!n q c:int. coprime(n,q) /\ n divides c /\ (c == &0) (mod q)
                ==> (n * q) divides c`]);;

let ML_A0S_PREIMAGE_SUBGROUP = prove
 (`!N q (bp:int^2^2->bool).
        bp subgroup_of special_linear_group(integer_mod_ring q)
        ==> {x | x IN congruence_subgroup_0 N /\
                 ring_matrix_map (ring_of_int (integer_mod_ring q)) x IN bp}
            subgroup_of special_linear_group integer_ring`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:int^2^2 | x IN congruence_subgroup_0 N /\
                 ring_matrix_map (ring_of_int (integer_mod_ring q)) x IN bp} =
    congruence_subgroup_0 N INTER
    {x | x IN group_carrier(special_linear_group integer_ring) /\
         ring_matrix_map (ring_of_int (integer_mod_ring q)) x IN bp}`
  SUBST1_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (SPEC `N:num` CONGRUENCE_SUBGROUP_0)) THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[CONGRUENCE_SUBGROUP_0] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
  EXISTS_TAC `special_linear_group(integer_mod_ring q):(int^2^2)group` THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MESON_TAC[GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD;
            group_epimorphism]);;

let ML_A0S_SQUARE_LEVEL_MEM = prove
 (`!N q y. prime q /\ ~(q divides N) /\
           y IN congruence_subgroup_0 (N * q) /\
           y IN principal_congruence_subgroup (q * q)
           ==> y IN principal_congruence_subgroup q INTER
                    congruence_subgroup_0 N /\
               cohcarrier_conj_lower q y IN
               principal_congruence_subgroup q INTER
               congruence_subgroup_0 N /\
               y IN congruence_subgroup_0 (N * q * q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `coprime(&N:int,&q) /\ ~(&q:int = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime; INT_OF_NUM_EQ] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  SPEC_TAC(`y:int^2^2`,`y:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_INTER; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              COHCARRIER_CONJ_LOWER_MAT2; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(&q * &q:int) divides c` THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `(&q * &q) * u:int = &q * (&q * u)` SUBST_ALL_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM(fun th ->
        if is_eq(concl th) then MP_TAC th THEN CONV_TAC INT_RING
        else NO_TAC)) THEN
  ASM_SMT_TAC[
    INTEGER_RULE
     `!a b q:int. (a == b) (mod (q * q)) ==> (a == b) (mod q)`;
    INTEGER_RULE `!q b:int. (q * q) divides b ==> q divides b`;
    INTEGER_RULE `!q u:int. q divides (q * (q * u))`;
    INTEGER_RULE `!q u:int. q divides (q * u)`;
    INTEGER_RULE `!q b:int. q divides (b * q)`;
    INTEGER_RULE `!n q m:int. (n * q) divides m ==> n divides m`;
    INTEGER_RULE
     `!n q u:int. coprime(n,q) /\ (n * q) divides (q * (q * u))
                  ==> n divides (q * u)`;
    INTEGER_RULE
     `!n q u:int. coprime(n,q) /\ (n * q) divides (q * (q * u))
                  ==> (n * q * q) divides (q * (q * u))`]);;

(* ------------------------------------------------------------------------- *)
(* The extension lemma at G = Gamma_0(N), Q = SL2(Z/q), red = reduction      *)
(* modulo q, for a subgroup bp of the image of the unipotent matrices: a     *)
(* homomorphism z of Gamma_0(N q) that is invariant under conjugation by     *)
(* Gamma_0(N) on Gamma(q) INTER Gamma_0(N) agrees on that group with a       *)
(* homomorphism w of Gamma_0(N). The hypotheses on SL2(Z/q) are those of     *)
(* ML_A0S_EXTENSION_OVER_EPIMORPHISM.                                        *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_INV_EXTENDS_BOREL = prove
 (`!(M:B group) N q (z:int^2^2->B) (bp:int^2^2->bool).
        coprime(N,q) /\
        (!a. a IN group_carrier M /\ group_pow M a 2 = group_id M
             ==> a = group_id M) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 (N * q)),M) z /\
        (!s k. s IN congruence_subgroup_0 N /\
               k IN principal_congruence_subgroup q INTER
                    congruence_subgroup_0 N
               ==> z(group_mul (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring) s k)
                      (group_inv (special_linear_group integer_ring) s)) =
                   z k) /\
        bp subgroup_of special_linear_group(integer_mod_ring q) /\
        (!b. b IN bp
             ==> ?t:int. b = ring_matrix_map
                              (ring_of_int (integer_mod_ring q))
                              (ring_mat2 (&1) t (&0) (&1))) /\
        (!x. x IN group_carrier(special_linear_group(integer_mod_ring q))
             ==> ?b. b IN bp /\
                     group_div (special_linear_group(integer_mod_ring q)) x b
                     IN derived_subgroup
                         (special_linear_group(integer_mod_ring q))) /\
        (!b. b IN bp /\
             b IN derived_subgroup(special_linear_group(integer_mod_ring q))
             ==> group_pow (special_linear_group(integer_mod_ring q)) b 2 =
                 group_id (special_linear_group(integer_mod_ring q))) /\
        (?n. !(xg:((int^2^2)->bool)group) f c.
                group_epimorphism
                 (xg,special_linear_group(integer_mod_ring q):
                     (int^2^2)group) f /\
                group_kernel
                 (xg,special_linear_group(integer_mod_ring q):
                     (int^2^2)group) f SUBSET
                group_centralizer xg (group_carrier xg) /\
                c IN group_kernel
                      (xg,special_linear_group(integer_mod_ring q):
                          (int^2^2)group) f /\
                c IN derived_subgroup xg
                ==> group_pow xg c (2 EXP n) = group_id xg)
        ==> ?w. group_homomorphism
                 (subgroup_generated (special_linear_group integer_ring)
                    (congruence_subgroup_0 N),M) w /\
                !k. k IN principal_congruence_subgroup q INTER
                         congruence_subgroup_0 N
                    ==> w k = z k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip ["cop"; "no2"; "zhom"; "inv"; "bpsub"; "bpu"; "cover"; "exp2";
            "pow2"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`N:num`; `q:num`] ML_A0S_REDQ_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "epi") (LABEL_TAC "kern")) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (special_linear_group integer_ring:(int^2^2)group)
      (congruence_subgroup_0 N)) = congruence_subgroup_0 N`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring:(int^2^2)group)
       (congruence_subgroup_0 N)`;
    `special_linear_group(integer_mod_ring q):(int^2^2)group`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)):int^2^2->int^2^2`;
    `M:B group`; `bp:int^2^2->bool`; `z:int^2^2->B`]
   ML_A0S_EXTENSION_OVER_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ML_A0S_HOM_RESTRICT THEN
    EXISTS_TAC `congruence_subgroup_0 (N * q)` THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ML_A0S_PREIMAGE_SUBGROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:int^2^2` THEN
      STRIP_TAC THEN
      USE_THEN "bpu" (fun th -> X_CHOOSE_TAC `t:int` (MATCH_MP th
       (ASSUME `ring_matrix_map (ring_of_int (integer_mod_ring q))
                 (x:int^2^2) IN bp`))) THEN
      MATCH_MP_TAC ML_A0S_UNIPOTENT_PREIMAGE THEN EXISTS_TAC `t:int` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wz"))) THEN
  EXISTS_TAC `w:int^2^2->B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:int^2^2` THEN
  REWRITE_TAC[IN_INTER; principal_congruence_subgroup; group_kernel;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN USE_THEN "wz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for every prime q not dividing N: the subgroup bp of the lemma   *)
(* ML_A0S_SL2_MOD_PRIME_COMPLEMENT, and the hypothesis on the central        *)
(* extensions of SL2(Z/q) from SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_CENTRAL_   *)
(* EXTENSION_POW2 (Library/sl2_prime_power_extensions.ml) at the type of the *)
(* cosets of Gamma_0(N).                                                     *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_INV_EXTENDS_SL2 = prove
 (`!(M:B group) N q (z:int^2^2->B).
        prime q /\ ~(q divides N) /\
        (!a. a IN group_carrier M /\ group_pow M a 2 = group_id M
             ==> a = group_id M) /\
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring)
            (congruence_subgroup_0 (N * q)),M) z /\
        (!s k. s IN congruence_subgroup_0 N /\
               k IN principal_congruence_subgroup q INTER
                    congruence_subgroup_0 N
               ==> z(group_mul (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring) s k)
                      (group_inv (special_linear_group integer_ring) s)) =
                   z k)
        ==> ?w. group_homomorphism
                 (subgroup_generated (special_linear_group integer_ring)
                    (congruence_subgroup_0 N),M) w /\
                !k. k IN principal_congruence_subgroup q INTER
                         congruence_subgroup_0 N
                    ==> w k = z k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(N:num,q) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` ML_A0S_SL2_MOD_PRIME_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bp:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `q:num` (INST_TYPE [`:(int^2^2)->bool`,`:E`]
    SPECIAL_LINEAR_GROUP_2_INTEGER_MOD_CENTRAL_EXTENSION_POW2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ML_A0S_INV_EXTENDS_BOREL THEN
  EXISTS_TAC `bp:int^2^2->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gluing: homomorphisms x of Gamma_0(N q) and y of its conjugate (the       *)
(* matrices of Gamma_0(N) with upper right entry divisible by q) that agree  *)
(* on Gamma(q) INTER Gamma_0(N) agree there with a homomorphism of           *)
(* Gamma_0(N) (after MCE_GLUE and MCE_LEMMA25 of FLT/cohdegeis.ml,           *)
(* without their statement on the entry 22, which is not needed here).       *)
(* ------------------------------------------------------------------------- *)

let ML_A0S_GLUE = prove
 (`!N q (M:B group) x y.
     prime q /\ ~(q divides N) /\ abelian_group M /\
     (!a. a IN group_carrier M /\ group_pow M a 2 = group_id M
          ==> a = group_id M) /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (N * q)),M) x /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma0_upper q INTER congruence_subgroup_0 N),M) y /\
     (!k. k IN principal_congruence_subgroup q INTER congruence_subgroup_0 N
          ==> x k = y k)
     ==> ?w. group_homomorphism
               (subgroup_generated (special_linear_group integer_ring)
                 (congruence_subgroup_0 N),M) w /\
             (!k. k IN principal_congruence_subgroup q INTER
                       congruence_subgroup_0 N
                  ==> w k = x k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ML_A0S_INV_EXTENDS_SL2 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `M:B group`; `x:int^2^2->B`;
                 `y:int^2^2->B`] ML_A0S_STAB) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let ML_A0S_LEMMA25 = prove
 (`!N q (M:B group) x z'.
     prime q /\ ~(q divides N) /\ abelian_group M /\
     (!a. a IN group_carrier M /\ group_pow M a 2 = group_id M
          ==> a = group_id M) /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (N * q)),M) x /\
     group_homomorphism
      (subgroup_generated (special_linear_group integer_ring)
        (congruence_subgroup_0 (N * q)),M) z' /\
     (!s. s IN congruence_subgroup_0 (N * q * q)
          ==> group_mul M (x s) (z' (cohcarrier_conj_lower q s)) =
              group_id M)
     ==> ?w. group_homomorphism
               (subgroup_generated (special_linear_group integer_ring)
                 (congruence_subgroup_0 N),M) w /\
             (!k. k IN principal_congruence_subgroup q INTER
                       congruence_subgroup_0 N
                  ==> w k = z' k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k IN principal_congruence_subgroup q INTER congruence_subgroup_0 N
        ==> (x:int^2^2->B) (cohcarrier_conj_upper q k) IN group_carrier M /\
            (z':int^2^2->B) k IN group_carrier M /\
            group_mul M (x (cohcarrier_conj_upper q k)) (z' k) = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `k:int^2^2`] ML_A0S_CU_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`] ML_A0S_GPRIN_LE) THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `k:int^2^2` o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `cohcarrier_conj_upper q k`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    RULE_ASSUM_TAC(SIMP_RULE[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                             CONGRUENCE_SUBGROUP_0]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `M:B group`; `z':int^2^2->B`;
     `\d:int^2^2. group_inv M ((x:int^2^2->B) (cohcarrier_conj_upper q d))`]
     ML_A0S_GLUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\d:int^2^2. group_inv M ((x:int^2^2->B) (cohcarrier_conj_upper q
           d))) =
        group_inv M o x o cohcarrier_conj_upper q`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `M:B group` THEN
      ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subgroup_generated (special_linear_group integer_ring)
                    (congruence_subgroup_0 (N * q))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ML_A0S_CU_HOM THEN
      ASM_MESON_TAC[PRIME_0];
      X_GEN_TAC `k:int^2^2` THEN DISCH_TAC THEN BETA_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ] THEN
      ASM_MESON_TAC[abelian_group]];
    DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:int^2^2->B` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE THEOREM: the step of Ihara's lemma from level N q to level N q^2.     *)
(* ========================================================================= *)

let ML_IHARA_STEP_SQUARE_GEN = prove
 (`!(r:R ring) (V:B group) (e:R->B->B) l0 N q x z'.
         prime q /\ ~(q divides N) /\ prime l0 /\ ~(l0 divides N * q) /\
         module r (V,e) /\
         (!a. a IN group_carrier V /\ group_pow V a 2 = group_id V
              ==> a = group_id V) /\
         x IN group_carrier(FST(cohcarrier_h1 (N * q)
                (group_carrier(unit_group(integer_mod_ring (N * q)))) (V,e)))
                    /\
         z' IN group_carrier(FST(cohcarrier_h1 (N * q)
                (group_carrier(unit_group(integer_mod_ring (N * q)))) (V,e)))
                    /\
         group_mul (FST(cohcarrier_h1 (N * q * q)
              (group_carrier(unit_group(integer_mod_ring (N * q * q))))
                  (V,e)))
          (cohcarrier_i_deg (N * q * q)
             (group_carrier(unit_group(integer_mod_ring (N * q * q)))) 1 x)
          (cohcarrier_i_deg (N * q * q)
             (group_carrier(unit_group(integer_mod_ring (N * q * q)))) q z') =
         group_id (FST(cohcarrier_h1 (N * q * q)
              (group_carrier(unit_group(integer_mod_ring (N * q * q))))
                  (V,e)))
         ==> ?w. w IN group_carrier(FST(cohcarrier_h1 N
                    (group_carrier(unit_group(integer_mod_ring N))) (V,e))) /\
                 cohcarrier_is_eis r (N * q)
                   (group_carrier(unit_group(integer_mod_ring (N * q))))
                       (V,e) l0
                   (group_div (FST(cohcarrier_h1 (N * q)
                      (group_carrier(unit_group(integer_mod_ring (N * q))))
                          (V,e)))
                    z' (cohcarrier_i_deg (N * q)
                      (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                          w)) /\
                 cohcarrier_is_eis r (N * q)
                   (group_carrier(unit_group(integer_mod_ring (N * q))))
                       (V,e) l0
                   (group_mul (FST(cohcarrier_h1 (N * q)
                      (group_carrier(unit_group(integer_mod_ring (N * q))))
                          (V,e)))
                    x (cohcarrier_i_deg (N * q)
                      (group_carrier(unit_group(integer_mod_ring (N * q)))) q
                          w))`,
  MAP_EVERY X_GEN_TAC
   [`r:R ring`; `M:B group`; `e:R->B->B`; `l0:num`; `N:num`; `q:num`;
    `x:int^2^2->B`; `z':int^2^2->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N = 0) /\ abelian_group(M:B group)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `prime q` THEN MESON_TAC[PRIME_0];
      UNDISCH_TAC `~((q:num) divides N)` THEN MESON_TAC[DIVIDES_0];
      MATCH_MP_TAC(ISPECL [`r:R ring`; `M:B group`; `e:R->B->B`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `congruence_subgroup_0 (N * q) SUBSET congruence_subgroup_0 N`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MESON_TAC[INTEGER_RULE `!n q c:int. (n * q) divides c ==> n divides c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN congruence_subgroup_0 (N * q * q)
        ==> group_mul M ((x:int^2^2->B) s)
             ((z':int^2^2->B) (cohcarrier_conj_lower q s)) = group_id M`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `s:int^2^2` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "cohcarrier_i_deg")) (concl th))) THEN
    ASM_REWRITE_TAC[COHCARRIER_H1_OPS; cohcarrier_i_deg; RESTRICTION;
                    COHCARRIER_GAMMA_H_TOP; o_THM; COHCARRIER_CONJ_LOWER_1;
                    I_THM];
    ALL_TAC] THEN
  (let cth = MATCH_MP ML_A0S_H1_CARRIER_TOP
     (ASSUME `module (r:R ring) (M:B group,e:R->B->B)`) in
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
       (congruence_subgroup_0 (N * q)),M) (x:int^2^2->B) /\
    group_homomorphism
     (subgroup_generated (special_linear_group integer_ring)
       (congruence_subgroup_0 (N * q)),M) (z':int^2^2->B)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[cth]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN congruence_subgroup_0 (N * q)
        ==> (z':int^2^2->B) k IN group_carrier M`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated (special_linear_group integer_ring)
         (congruence_subgroup_0 (N * q)),M) (z':int^2^2->B)` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `M:B group`; `x:int^2^2->B`;
                 `z':int^2^2->B`] ML_A0S_LEMMA25) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (congruence_subgroup_0 N) (w:int^2^2->B)` THEN
  ABBREV_TAC `wr = RESTRICTION (congruence_subgroup_0 N) (w:int^2^2->B)` THEN
  SUBGOAL_THEN
   `(wr:int^2^2->B) IN group_carrier(FST(cohcarrier_h1 N
      (group_carrier(unit_group(integer_mod_ring N)))
      (M:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[cth] THEN EXPAND_TAC "wr" THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN EXISTS_TAC `w:int^2^2->B` THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
                 RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d = 1 \/ d = q
        ==> cohcarrier_i_deg (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q)))) d
                  (wr:int^2^2->B)
            IN group_carrier(FST(cohcarrier_h1 (N * q)
              (group_carrier(unit_group(integer_mod_ring (N * q))))
              (M:B group,e:R->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `d:num`] AUXLEVEL_LEVEL_LE_TOP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `N:num`; `(N:num) * q`;
      `group_carrier(unit_group(integer_mod_ring N))`;
      `group_carrier(unit_group(integer_mod_ring (N * q)))`; `d:num`;
      `M:B group`; `e:R->B->B`] COHCARRIER_I_DEG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ANTS_TAC THENL
     [UNDISCH_TAC `d = 1 \/ d = q` THEN UNDISCH_TAC `~(q = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ML_IHARA_CONGRUENCE_CLASS_IS_EIS THEN
    EXISTS_TAC `(q:num) * q` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k IN congruence_subgroup_0 (N * q)
          ==> group_div (FST(cohcarrier_h1 (N * q)
                (group_carrier(unit_group(integer_mod_ring (N * q))))
                (M:B group,e:R->B->B))) z'
               (cohcarrier_i_deg (N * q)
                 (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
                     (wr:int^2^2->B)) k =
              group_div M ((z':int^2^2->B) k) (w k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:int^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:R ring`; `M:B group`; `e:R->B->B`; `(N:num) * q`;
        `z':int^2^2->B`;
        `cohcarrier_i_deg (N * q)
           (group_carrier(unit_group(integer_mod_ring (N * q)))) 1
               (wr:int^2^2->B)`;
        `k:int^2^2`] ML_A0S_H1_DIV_APPLY) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(k:int^2^2) IN congruence_subgroup_0 N` ASSUME_TAC THENL
       [UNDISCH_TAC `(k:int^2^2) IN congruence_subgroup_0 (N * q)` THEN
        UNDISCH_TAC
         `congruence_subgroup_0 (N * q) SUBSET congruence_subgroup_0 N` THEN
        MESON_TAC[SUBSET];
        ALL_TAC] THEN
      EXPAND_TAC "wr" THEN
      REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; COHCARRIER_GAMMA_H_TOP;
                  o_THM; COHCARRIER_CONJ_LOWER_1; I_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `y:int^2^2`]
      ML_A0S_SQUARE_LEVEL_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_DIV_REFL];
    MATCH_MP_TAC ML_IHARA_CONGRUENCE_CLASS_IS_EIS THEN
    EXISTS_TAC `(q:num) * q` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k IN congruence_subgroup_0 (N * q)
          ==> group_mul (FST(cohcarrier_h1 (N * q)
                (group_carrier(unit_group(integer_mod_ring (N * q))))
                (M:B group,e:R->B->B))) x
               (cohcarrier_i_deg (N * q)
                 (group_carrier(unit_group(integer_mod_ring (N * q)))) q
                     (wr:int^2^2->B)) k =
              group_mul M ((x:int^2^2->B) k) (w (cohcarrier_conj_lower q k))`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:int^2^2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `q:num`; `k:int^2^2`] ML_A0S_CL_MEM) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN EXPAND_TAC "wr" THEN
      REWRITE_TAC[COHCARRIER_H1_OPS; RESTRICTION; COHCARRIER_GAMMA_H_TOP;
                  cohcarrier_i_deg; o_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`; `y:int^2^2`]
      ML_A0S_SQUARE_LEVEL_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]));;

the_interface := ml_a0_step_saved_interface;;
type_invention_error := ml_a0_step_saved_tie;;
