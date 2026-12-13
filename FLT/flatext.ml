(* ========================================================================= *)
(* Parts of the unipotent case for the flat deformation bound. The setting   *)
(* is that of unipotentflat.ml's FLAT_TANGENT_BOUND_QBAR: c is an            *)
(* algebraically closed field algebraic over Q_p through h, p is odd, Z_p =  *)
(* padic_integer_ring p sits in c through u = h o padic_integer_inclusion p, *)
(* and the nonarchimedean absolute value av of c has the integral closure of *)
(* Z_p as its closed unit ball. The Galois group of c over Z_p through u is  *)
(* the one over Q_p (hopfkummer.ml's GALOIS_GROUP_FIELD_OF_FRACTIONS), and   *)
(* its inertia elements are the t with av(t y - y) < 1 whenever av y <= 1.   *)
(*                                                                           *)
(* A3's direction. A finite flat cocommutative Hopf algebra s over Z_p with  *)
(* local Cartier dual, all of whose points are killed by p, has no point q   *)
(* <> 1 on which every inertia element acts by its exponent on the p-th      *)
(* roots of unity (HOPF_POINTS_PADIC_LOCAL_DUAL_NO_CYCLOTOMIC, the converse  *)
(* of flatcases.ml's HOPF_POINTS_PADIC_UNIPOTENT). The points with this      *)
(* inertia action form a Galois-stable subgroup N                            *)
(* (HOPF_POINTS_PADIC_CYCLOTOMIC_SUBGROUP, by flatcases.ml's                 *)
(* PADIC_INERTIA_CONJUGATE). If q <> 1 lay in N, some Cartier point ph1      *)
(* would pair nontrivially with q (CARTIER_PAIRING_SEPARATES_POINTS), so     *)
(* hopfkummer.ml's integral idempotent for the class of the unit Cartier     *)
(* point (PADIC_CARTIER_CLASS_IDEMPOTENT) would take the values 1 at the     *)
(* unit point and 0 at ph1. But any two Z_p-algebra maps of a local Cartier  *)
(* ring into the unit ball agree modulo its open unit ball: for an integral  *)
(* extension s of r with s local and an r-point, the preimage of a prime     *)
(* over a maximal ideal of r is maximal (Algebra/integral.ml's               *)
(* MAXIMAL_IDEAL_INTEGRAL_EXTENSION), so it contains the kernel of the       *)
(* r-point (LOCAL_INTEGRAL_EXTENSION_POINTS_CONGRUENT). So the difference 1  *)
(* of the two values would have absolute value < 1.                          *)
(*                                                                           *)
(* The continuous crossed homomorphisms z of the Galois group into the       *)
(* adjoint module whose tangent lifts E_z are flat form a subgroup           *)
(* (FLAT_TANGENT_COCYCLES_SUBGROUP): this is flatlocal.ml's                  *)
(* FLAT_CONDITION_COCYCLES, whose open-kernel condition is continuity        *)
(* (contlocal.ml's LIFT_KERNEL_TANGENT_LIFT_OPEN). With the k-multiples it   *)
(* is a k-submodule of the product module (FLAT_TANGENT_COCYCLES_SUBMODULE): *)
(* for a unit a, (v,w) |-> (v,a w) is a Galois-equivariant isomorphism of    *)
(* E_z onto E_(a z) (finflat.ml's FLAT_GALOIS_MODULE_ISOMORPHIC), and a = 0  *)
(* gives the zero cocycle, the identity of the subgroup. For such z, E_z has *)
(* a unipotent model (FLAT_TANGENT_LIFT_UNIPOTENT_MODEL): flatcases.ml's     *)
(* FLAT_GALOIS_MODULE_PADIC_UNIPOTENT applies, since E_z is killed by p and  *)
(* an omega point (v,w) of E_z has v, and then w, an omega point of V = k^2, *)
(* which is 0 by A3's direction on the unipotent model of V.                 *)
(*                                                                           *)
(* Needs: FLT/flattangent.ml (the setting of FLAT_TANGENT_BOUND_QBAR of      *)
(* FLT/unipotentflat.ml; its closure has flatcases.ml, hopfpoints.ml,        *)
(* flatlocal.ml, contlocal.ml, hopfkummer.ml, deformation.ml and             *)
(* finflat.ml).                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

needs "FLT/flattangent.ml";;

(* ------------------------------------------------------------------------- *)
(* Algebra maps of an integral local extension modulo a prime.               *)
(*                                                                           *)
(* Let s be an integral extension of r by h, local, with an r-point e. Two   *)
(* algebra maps f, f' of s into a ring t agree modulo every prime n of t     *)
(* whose preimage under t's structure map contains a maximal ideal m of r    *)
(* (LOCAL_INTEGRAL_EXTENSION_POINTS_CONGRUENT): the preimage of n under f is *)
(* a prime of s over m, hence maximal (MAXIMAL_IDEAL_INTEGRAL_EXTENSION),    *)
(* hence it contains the proper ideal ker e and so x - h(e x).               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_INTEGRAL_EXTENSION_POINTS_CONGRUENT = prove
 (`!r s t (h:A->B) (u:A->C) e m n f f' x.
        integral_extension (r,s) h /\ local_ring s /\
        algebra_homomorphism (r,s,r) (h,(\a. a)) e /\
        maximal_ideal r m /\ prime_ideal t n /\
        (!a. a IN m ==> u a IN n) /\
        algebra_homomorphism (r,s,t) (h,u) f /\
        algebra_homomorphism (r,s,t) (h,u) f' /\
        x IN ring_carrier s
        ==> ring_sub t (f x) (f' x) IN n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(e:B->A) x IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)((e:B->A) x) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `proper_ideal s {y | y IN ring_carrier s /\ (e:B->A) y IN {ring_0 r}}`
  ASSUME_TAC THENL
   [REWRITE_TAC[proper_ideal; PSUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[RING_IDEAL_0];
      SET_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_FORALL_THM] THEN
      EXISTS_TAC `ring_1 s:B` THEN REWRITE_TAC[RING_1] THEN
      MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `e:B->A`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[MAXIMAL_IDEAL_EXISTS; TRIVIAL_RING_10]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub s x ((h:A->B)((e:B->A) x)) IN
    {y | y IN ring_carrier s /\ (e:B->A) y IN {ring_0 r}}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `e:B->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:B->C. ring_homomorphism(s,t) k /\
             (!a. a IN ring_carrier r ==> k((h:A->B) a) = (u:A->C) a)
             ==> ring_sub t (k x) (u((e:B->A) x)) IN n`
  (LABEL_TAC "cong") THENL
   [X_GEN_TAC `k:B->C` THEN STRIP_TAC THEN
    ABBREV_TAC `q = {y | y IN ring_carrier s /\ (k:B->C) y IN n}` THEN
    SUBGOAL_THEN `prime_ideal s (q:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `t:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `{a | a IN ring_carrier r /\ (h:A->B) a IN q} = m`
    ASSUME_TAC THENL
     [ABBREV_TAC `Q = {a | a IN ring_carrier r /\ (h:A->B) a IN q}` THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `q:B->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
      SUBGOAL_THEN `(m:A->bool) SUBSET Q` ASSUME_TAC THENL
       [EXPAND_TAC "Q" THEN EXPAND_TAC "q" THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
         [ASM_SMT_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
      REWRITE_TAC[maximal_ideal; PSUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal s (q:B->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `q:B->bool`]
        MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `q:B->bool`;
                   `{y | y IN ring_carrier s /\ (e:B->A) y IN {ring_0 r}}`]
      LOCAL_RING_PROPER_IDEAL_SUBSET_MAXIMAL) THEN
    ASM_REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub s x ((h:A->B)((e:B->A) x))`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `k:B->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "cong" (MP_TAC o SPEC `f:B->C`) THEN
  USE_THEN "cong" (MP_TAC o SPEC `f':B->C`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:B->C) x IN ring_carrier t /\ (f':B->C) x IN ring_carrier t /\
    (u:A->C)((e:B->A) x) IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      SUBGOAL_THEN `(u:A->C)((e:B->A) x) = (f:B->C)((h:A->B)(e x))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub t ((f:B->C) x) (f' x) =
    ring_sub t (ring_sub t (f x) ((u:A->C)((e:B->A) x)))
               (ring_sub t (f' x) (u(e x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub t (a:C) b = ring_sub t (ring_sub t a z) (ring_sub t b z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;


(* ------------------------------------------------------------------------- *)
(* Points with the cyclotomic inertia action (A3's direction).               *)
(*                                                                           *)
(* The points q of s on which every inertia element t acts as q |-> q^n, n   *)
(* the exponent of t on the p-th roots of unity, form a subgroup stable      *)
(* under the Galois group (HOPF_POINTS_PADIC_CYCLOTOMIC_SUBGROUP): for t' in *)
(* G the conjugate t'^-1 t t' is an inertia element with the same exponent   *)
(* (PADIC_INERTIA_CONJUGATE), and t o (t' o q) = t' o ((t'^-1 t t') o q).    *)
(* With a local Cartier dual and points killed by p, only q = 1 has this     *)
(* action (HOPF_POINTS_PADIC_LOCAL_DUAL_NO_CYCLOTOMIC): otherwise the        *)
(* integral idempotent v of PADIC_CARTIER_CLASS_IDEMPOTENT for the class of  *)
(* the unit Cartier point would take the values 1 and 0 at the unit point    *)
(* and at a Cartier point ph1 with <q,ph1> <> 1, while the two points agree  *)
(* modulo the open unit ball m_c on the dual basis (the first section at t = *)
(* the unit ball O_c and n = m_c).                                           *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_CYCLOTOMIC_SUBGROUP = prove
 (`!p (c:C ring) h av (s:B ring) hs d e i N.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c av /\
        (!x. x IN ring_carrier c
             ==> (av x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        N = {q | q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) /\
                 !t n. t IN group_carrier
                              (galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ av y <= &1
                            ==> av(ring_sub c (t y) y) < &1) /\
                       (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                            ==> t z = ring_pow c z n)
                       ==> hopf_point_action s t q =
                           group_pow (hopf_point_group
                                       (padic_integer_ring p,s,c)
                                       (hs,h o padic_integer_inclusion p)
                                       (d,e,i)) q n}
        ==> N subgroup_of
            hopf_point_group (padic_integer_ring p,s,c)
             (hs,h o padic_integer_inclusion p) (d,e,i) /\
            (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) /\
                   q IN N
                   ==> hopf_point_action s t q IN N)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `Gal = galois_group(padic_integer_ring p,c:C ring)
            (u:(num->int->bool)->C)` THEN
  ABBREV_TAC
   `GG = hopf_point_group (padic_integer_ring p,s:B ring,c:C ring)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)` THEN
  ABBREV_TAC
   `P = hopf_points (padic_integer_ring p,s:B ring,c:C ring)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,s) (hs:(num->int->bool)->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `abelian_group(GG:(B->C)group)` ASSUME_TAC THENL
   [EXPAND_TAC "GG" THEN MATCH_MP_TAC ABELIAN_HOPF_POINT_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier Gal
        ==> group_homomorphism(GG,GG)
              (hopf_point_action (s:B ring) (t:C->C))`
  (LABEL_TAC "hom") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[GSYM group_automorphism] THEN EXPAND_TAC "GG" THEN
    MATCH_MP_TAC HOPF_POINT_ACTION_AUTOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t t' x. t IN group_carrier Gal /\ t' IN group_carrier Gal /\
             x IN P
             ==> hopf_point_action (s:B ring) (group_mul Gal t t') x =
                 hopf_point_action s (t:C->C) (hopf_point_action s t' x)`
  (LABEL_TAC "act") THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`]
      HOPF_POINT_ACTION_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[group_action] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier Gal /\ x IN P
          ==> hopf_point_action (s:B ring) (t:C->C) x IN P`
  (LABEL_TAC "actP") THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`]
      HOPF_POINT_ACTION_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[group_action] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `N:(B->C)->bool`)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[GROUP_ID]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_POW_ID] THEN
      USE_THEN "hom" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B->C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "omx")) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[GROUP_INV]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
      USE_THEN "hom" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B->C` o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "omx" (MP_TAC o SPECL [`t:C->C`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_INV_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B->C`; `y:B->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "omx"))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "omy"))) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
      USE_THEN "hom" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:B->C`; `y:B->C`] o
                 MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "omx" (MP_TAC o SPECL [`t:C->C`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "omy" (MP_TAC o SPECL [`t:C->C`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_POW THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t':C->C`; `q:B->C`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "omq"))) THEN
  CONJ_TAC THENL [USE_THEN "actP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inert") (LABEL_TAC "mu"))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `av:C->real`; `t':C->C`; `t:C->C`; `n:num`]
    PADIC_INERTIA_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t1 = group_mul Gal (group_inv Gal (t':C->C))
                     (group_mul Gal (t:C->C) t')` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(t1:C->C) IN group_carrier Gal` ASSUME_TAC THENL
   [EXPAND_TAC "t1" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul Gal (t':C->C) t1 = group_mul Gal t t'`
  ASSUME_TAC THENL
   [EXPAND_TAC "t1" THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "omq" (MP_TAC o SPECL [`t1:C->C`; `n:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `hopf_point_action (s:B ring) (t:C->C) (hopf_point_action s t' q) =
    hopf_point_action s (t':C->C) (hopf_point_action s t1 (q:B->C))`
  SUBST1_TAC THENL
   [USE_THEN "act" (MP_TAC o SPECL [`t:C->C`; `t':C->C`; `q:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "act" (MP_TAC o SPECL [`t':C->C`; `t1:C->C`; `q:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "hom" (MP_TAC o SPEC `t':C->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:B->C`; `n:num`] o
             MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[]);;


let HOPF_POINTS_PADIC_LOCAL_DUAL_NO_CYCLOTOMIC = prove
 (`!p (c:C ring) h av (s:B ring) hs d e i q.
   prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
   algebraic_extension(padic_number_field p,c) h /\
   nonarchimedean_absolute_value c av /\
   (!x. x IN ring_carrier c
        ==> (av x <= &1 <=>
             integral_element (padic_integer_ring p,c)
              (h o padic_integer_inclusion p) x)) /\
   hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
   hopf_cocommutative (padic_integer_ring p,s) hs d /\
   finite_algebra (padic_integer_ring p,s) hs /\
   flat_algebra (padic_integer_ring p,s) hs /\
   local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
   (!q. q IN hopf_points (padic_integer_ring p,s,c)
              (hs,h o padic_integer_inclusion p)
        ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
            group_id (hopf_point_group (padic_integer_ring p,s,c)
                       (hs,h o padic_integer_inclusion p) (d,e,i))) /\
   q IN hopf_points (padic_integer_ring p,s,c)
         (hs,h o padic_integer_inclusion p) /\
   (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
            (!y. y IN ring_carrier c /\ av y <= &1
                 ==> av(ring_sub c (t y) y) < &1) /\
            (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                 ==> t z = ring_pow c z n)
            ==> hopf_point_action s t q =
                group_pow (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i)) q n)
   ==> q = group_id (hopf_point_group (padic_integer_ring p,s,c)
                      (hs,h o padic_integer_inclusion p) (d,e,i))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `Gal = galois_group(padic_integer_ring p,c:C ring)
            (u:(num->int->bool)->C)` THEN
  ABBREV_TAC
   `GG = hopf_point_group (padic_integer_ring p,s:B ring,c:C ring)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)` THEN
  ABBREV_TAC
   `P = hopf_points (padic_integer_ring p,s:B ring,c:C ring)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,s) (hs:(num->int->bool)->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (padic_integer_ring p,s)
                  (hs:(num->int->bool)->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  (* Bases, the Cartier dual sc and its points PD *)
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`] FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    ALGEBRA_MODULE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->B->(num->int->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->(num->int->bool))->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> (l:B->B->num->int->bool) y IN
            ring_carrier(cartier_ring (padic_integer_ring p,s)
                           (hs:(num->int->bool)->B) (d,e))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                   `hs:(num->int->bool)->B`;
                   `d:B->(B#B->(num->int->bool))->bool`;
                   `e:B->(num->int->bool)`; `i:B->B`] CARTIER_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `sc = cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)` THEN
  ABBREV_TAC
   `hc = \a. RESTRICTION (ring_carrier s)
              (\x. ring_mul (padic_integer_ring p) a
                    ((e:B->(num->int->bool)) x))` THEN
  ABBREV_TAC
   `PD = hopf_points (padic_integer_ring p,sc:(B->num->int->bool)ring,
                      c:C ring)
          (hc:(num->int->bool)->B->num->int->bool,u:(num->int->bool)->C)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,sc)
      (hc:(num->int->bool)->B->(num->int->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                   `hs:(num->int->bool)->B`;
                   `d:B->(B#B->(num->int->bool))->bool`;
                   `e:B->(num->int->bool)`; `i:B->B`]
      RING_HOMOMORPHISM_CARTIER_RING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `bd:(B->(num->int->bool))->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `c:C ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->(num->int->bool). ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `bd:(B->(num->int->bool))->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(b:B->bool) <= CARD(PD:((B->num->int->bool)->C)->bool)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism
     (padic_integer_ring p,sc,padic_integer_ring p) (hc,(\a. a))
     (\ph:B->num->int->bool. ph (ring_1 s))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "hopf_algebra" &&
      free_in `sc:(B->num->int->bool)ring` (concl th))) THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  (* The identity points *)
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP (MESON[GROUP_ID]
     `group_id (G:(B->C)group) = x ==> x IN group_carrier G`) o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `c:C ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->(num->int->bool). ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP (MESON[GROUP_ID]
     `group_carrier (G:((B->num->int->bool)->C)group) = Pts /\
      group_id G = x ==> x IN Pts`)
     (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))))) THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s)
      ((u:(num->int->bool)->C) o (e:B->num->int->bool)) IN P`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier sc)
      ((u:(num->int->bool)->C) o (\ph:B->num->int->bool. ph (ring_1 s)))
    IN PD`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `phe = RESTRICTION (ring_carrier sc)
           ((u:(num->int->bool)->C) o
            (\ph:B->num->int->bool. ph (ring_1 s)))` THEN
  (* The cyclotomic exponent chi *)
  ABBREV_TAC
   `chi = \t:C->C. @n. !y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                           ==> t y = ring_pow c y n` THEN
  SUBGOAL_THEN
   `!t z. t IN group_carrier Gal /\
          (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
               ==> av(ring_sub c (t y) y) < &1) /\
          z IN ring_carrier c /\ ring_pow c z p = ring_1 c
          ==> t z = ring_pow c z ((chi:(C->C)->num) t)`
  (LABEL_TAC "chispec") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "Gal" THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_automorphism c (t:C->C)` THEN
      SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `t:C->C`]
      RING_HOMOMORPHISM_ROOTS_OF_UNITY_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    EXPAND_TAC "chi" THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The omega points N *)
  ABBREV_TAC
   `N = {q':B->C | q' IN P /\
                   !t n. t IN group_carrier Gal /\
                         (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                              ==> av(ring_sub c (t y) y) < &1) /\
                         (!z. z IN ring_carrier c /\
                              ring_pow c z p = ring_1 c
                              ==> t z = ring_pow c z n)
                         ==> hopf_point_action s t q' = group_pow GG q' n}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `av:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`; `N:(B->C)->bool`]
    HOPF_POINTS_PADIC_CYCLOTOMIC_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t q'. t IN group_carrier Gal /\
           (!y. y IN ring_carrier c /\ (av:C->real) y <= &1
                ==> av(ring_sub c (t y) y) < &1) /\
           q' IN N
           ==> hopf_point_action (s:B ring) t q' =
               group_pow GG q' ((chi:(C->C)->num) t)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "chispec" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:B->C) IN N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The idempotent v for the class of phe *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `av:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->num->int->bool)->bool`;
                 `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                 `l:B->B->num->int->bool`; `N:(B->C)->bool`;
                 `chi:(C->C)->num`; `phe:(B->num->int->bool)->C`]
    PADIC_CARTIER_CLASS_IDEMPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->C` MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v1") (LABEL_TAC "v2")) THEN
  SUBGOAL_THEN
   `group_id GG =
    RESTRICTION (ring_carrier s)
      ((u:(num->int->bool)->C) o (e:B->num->int->bool))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`] HOPF_POINT_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  (* A Cartier point ph1 with <q,ph1> <> 1 *)
  SUBGOAL_THEN
   `?ph1. ph1 IN PD /\
          ~(ring_sum c b
             (\y. ring_mul c ((q:B->C) y)
                    (ph1((l:B->B->num->int->bool) y))) = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(q = RESTRICTION (ring_carrier s)
              ((u:(num->int->bool)->C) o (e:B->num->int->bool)))` THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`; `q:B->C`;
                   `RESTRICTION (ring_carrier s)
                      ((u:(num->int->bool)->C) o (e:B->num->int->bool))`]
      CARTIER_PAIRING_SEPARATES_POINTS) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `ph:(B->num->int->bool)->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`;
                   `ph:(B->num->int->bool)->C`; `q:B->C`]
      CARTIER_PAIRING_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The values of v at phe and ph1 *)
  SUBGOAL_THEN
   `ring_sum c b
     (\y. ring_mul c ((v:B->C) y)
            ((phe:(B->num->int->bool)->C) ((l:B->B->num->int->bool) y))) =
    ring_1 c`
  ASSUME_TAC THENL
   [USE_THEN "v2" (MP_TAC o SPEC `phe:(B->num->int->bool)->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum c b
     (\y. ring_mul c ((v:B->C) y)
            ((ph1:(B->num->int->bool)->C) ((l:B->B->num->int->bool) y))) =
    ring_0 c`
  ASSUME_TAC THENL
   [USE_THEN "v2" (MP_TAC o SPEC `ph1:(B->num->int->bool)->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:B->C`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->num->int->bool)->bool`;
                   `e:B->num->int->bool`; `i:B->B`; `b:B->bool`;
                   `l:B->B->num->int->bool`;
                   `ph1:(B->num->int->bool)->C`; `q:B->C`]
      CARTIER_PAIRING_UNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The unit ball O_c and the open unit ball m_c *)
  ABBREV_TAC `oc = {y | y IN ring_carrier c /\ (av:C->real) y <= &1}` THEN
  ABBREV_TAC `mc = {y | y IN ring_carrier c /\ (av:C->real) y < &1}` THEN
  SUBGOAL_THEN
   `(oc:C->bool) subring_of c /\
    maximal_ideal (subring_generated c oc) (mc:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oc"; "mc"] THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL] THEN
    MP_TAC(ISPECL [`c:C ring`; `av:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph. ph IN PD
         ==> algebra_homomorphism
              (padic_integer_ring p,sc,subring_generated c oc) (hc,u)
              (ph:(B->num->int->bool)->C)`
  ASSUME_TAC THENL
   [X_GEN_TAC `ph:(B->num->int->bool)->C` THEN EXPAND_TAC "PD" THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `z:B->num->int->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "oc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(ph:(B->num->int->bool)->C) z IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`sc:(B->num->int->bool)ring`;
      `hc:(num->int->bool)->B->num->int->bool`] THEN
    ASM_REWRITE_TAC[algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)}
        ==> (u:(num->int->bool)->C) a IN mc`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism(padic_integer_ring p,subring_generated c oc)
                       (u:(num->int->bool)->C)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
      EXPAND_TAC "oc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `(u:(num->int->bool)->C) a IN ring_carrier c`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated c (oc:C->bool)`;
                   `u:(num->int->bool)->C`; `mc:C->bool`]
      RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}
      SUBSET {a | a IN ring_carrier(padic_integer_ring p) /\
                  (u:(num->int->bool)->C) a IN mc}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `p:num` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
        MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
          concl th = `ring_monomorphism(integer_ring,padic_integer_ring p)
                                       (padic_integer_map p)`)) THEN
      REWRITE_TAC[INTEGER_RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    SUBGOAL_THEN
     `(u:(num->int->bool)->C)(ring_of_num (padic_integer_ring p) p) =
      ring_of_num c p`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `av:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* phe and ph1 agree modulo m_c on the dual basis *)
  SUBGOAL_THEN
   `!y. y IN b
        ==> ring_sub c
             ((phe:(B->num->int->bool)->C) ((l:B->B->num->int->bool) y))
             ((ph1:(B->num->int->bool)->C) (l y)) IN mc`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->num->int->bool)ring`;
                   `subring_generated c (oc:C->bool)`;
                   `hc:(num->int->bool)->B->num->int->bool`;
                   `u:(num->int->bool)->C`;
                   `\ph:B->num->int->bool. ph (ring_1 s)`;
                   `ideal_generated (padic_integer_ring p)
                      {padic_integer_map p (&p)}`;
                   `mc:C->bool`; `phe:(B->num->int->bool)->C`;
                   `ph1:(B->num->int->bool)->C`;
                   `(l:B->B->num->int->bool) y`]
      LOCAL_INTEGRAL_EXTENSION_POINTS_CONGRUENT) THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
                 MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  (* The difference of the values is in m_c *)
  SUBGOAL_THEN
   `!y. y IN b
        ==> (v:B->C) y IN ring_carrier c /\
            (phe:(B->num->int->bool)->C) ((l:B->B->num->int->bool) y) IN
            ring_carrier c /\
            (ph1:(B->num->int->bool)->C) (l y) IN ring_carrier c`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!ph z. ph IN PD /\ z IN ring_carrier sc
             ==> (ph:(B->num->int->bool)->C) z IN ring_carrier c`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN EXPAND_TAC "PD" THEN
      REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
      SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "v1" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(l:B->B->num->int->bool) y IN ring_carrier sc` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(av:C->real)
     (ring_sub c
       (ring_sum c b
         (\y. ring_mul c ((v:B->C) y)
                ((phe:(B->num->int->bool)->C) ((l:B->B->num->int->bool) y))))
       (ring_sum c b
         (\y. ring_mul c (v y) ((ph1:(B->num->int->bool)->C) (l y))))) < &1`
  MP_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`;
                   `\y. ring_mul c ((v:B->C) y)
                          ((phe:(B->num->int->bool)->C)
                            ((l:B->B->num->int->bool) y))`;
                   `\y. ring_mul c ((v:B->C) y)
                          ((ph1:(B->num->int->bool)->C)
                            ((l:B->B->num->int->bool) y))`;
                   `b:B->bool`] RING_SUM_SUB) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:B->C) y IN ring_carrier c /\ (av:C->real)(v y) <= &1`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "v1" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub c ((phe:(B->num->int->bool)->C) ((l:B->B->num->int->bool) y))
                 ((ph1:(B->num->int->bool)->C) (l y)) IN mc`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `mc:C->bool` (concl th) &&
        free_in `phe:(B->num->int->bool)->C` (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; RING_SUB; RING_MUL] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(x:real) * y <= &1 * y /\ y < &1 ==> x * y < &1`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_SUB];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUB_RZERO; RING_1] THEN
  MP_TAC(ISPECL [`c:C ring`; `av:C->real`] ABSOLUTE_VALUE_1) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; FIELD_NONTRIVIAL] THEN
  REAL_ARITH_TAC);;

