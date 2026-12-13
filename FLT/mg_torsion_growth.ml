(* ========================================================================= *)
(* THE GROWTH OF THE p-POWER TORSION OF AN ABELIAN GROUP FROM THE COUNTS OF  *)
(* THE FIXED POINTS OF THE ITERATES OF AN ENDOMORPHISM.                      *)
(*                                                                           *)
(* G is an abelian group, p a prime and f an endomorphism of G. Write P for  *)
(* the elements of G of p-power order and F k for the elements of P fixed    *)
(* by the p^k-th iterate of f. If every element of P lies in some F k and    *)
(* F k has p^(d k + c) elements for every k, then the number of elements of  *)
(* G killed by p^e is p^(d e) up to constant factors:                        *)
(*  ABELIAN_GROUP_TORSION_GROWTH_FROM_FIXED_PRIMARY   there are c2 and a     *)
(*     nonzero c1 such that for every e the elements killed by p^e are       *)
(*     finite in number, at most c2 p^(d e) and at least p^(d e) / c1;       *)
(*  ABELIAN_GROUP_TORSION_CARD_LE_FROM_FIXED_PRIMARY  the upper half, from   *)
(*     upper bounds p^(d k + c) for the F k alone;                           *)
(*  ABELIAN_GROUP_TORSION_CARD_GE_FROM_FIXED_PRIMARY  the lower half, from   *)
(*     lower bounds p^(d k + c) for the finite sets F k and the finiteness   *)
(*     of the elements killed by p;                                          *)
(*  ABELIAN_GROUP_TORSION_GROWTH_FROM_FIXED_PRIMARY_EVENTUALLY  the same     *)
(*     with the counts known from some k0 on only (F (k0 + k) has            *)
(*     p^(d k + c) elements), as for multiplication by 3 on the 2-power      *)
(*     roots of unity, where F 0, F 1, F 2, .. have 2, 8, 16, .. elements.   *)
(*                                                                           *)
(* THE STRUCTURE BEHIND IT (no counts, p any number):                        *)
(*  ABELIAN_GROUP_FIXED_PRIMARY_ROOTS  if the elements killed by p are       *)
(*     finite in number and every element of P lies in some F k, then from   *)
(*     some k0 on F (k + j) is the set of the p^j-th roots in P of the       *)
(*     elements of F k;                                                      *)
(*  ABELIAN_GROUP_FIXED_PRIMARY_SANDWICH  if moreover the F k are finite,    *)
(*     the elements killed by p^j lie in F (k0 + j), and F (k0 + j) lies in  *)
(*     the elements killed by p^(e0 + j), for all j.                         *)
(*                                                                           *)
(* THE PROOF. The elements killed by p are finite in number (ABELIAN_GROUP_  *)
(* TORSIONBY_FINITE_FROM_FIXED_PRIMARY), so one iterate g of f fixes them    *)
(* all, and its p-th iterate h fixes the elements killed by p^2: if g fixes  *)
(* x^p then y = g x / x is killed by p, so g y = y and the p-th iterate of   *)
(* g sends x to x y^p = x (GROUP_HOMOMORPHISM_ITER_MUL_FIXED). For an        *)
(* endomorphism h that fixes the elements killed by p^2 and an x of p-power  *)
(* order, the p-th iterate of h fixes x if and only if h fixes x^p: if it    *)
(* does, then by induction on the order of x also h fixes x^(p^2), so        *)
(* y = h x / x is killed by p^2 and fixed by h, the p-th iterate sends x to  *)
(* x y^p, and y^p = 1 (GROUP_HOMOMORPHISM_POW_FIXED_FROM_ITER; the converse  *)
(* is GROUP_HOMOMORPHISM_ITER_FIXED_FROM_POW). Iterating this gives the      *)
(* roots (GROUP_HOMOMORPHISM_ITER_EXP_FIXED_POW), and the two inclusions of  *)
(* the sandwich turn the counts of the F k into bounds for the torsion.      *)
(*                                                                           *)
(* The file pins the numeral priority after its needs line and restores the  *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

let mg_torsion_growth_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pic0_count.ml";;
type_invention_error := true;;

let mg_torsion_growth_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* Finite sets, iterates, powers in groups.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Finitely many points, each with a property P k x for some index k that is *)
(* kept when k grows, have it for one common k.                              *)
(* ------------------------------------------------------------------------- *)

let FINITE_MONOTONE_COMMON_INDEX = prove
 (`!(P:num->A->bool) s.
        FINITE s /\ (!x. x IN s ==> ?k. P k x) /\
        (!x k k'. P k x /\ k <= k' ==> P k' x)
        ==> ?k. !x. x IN s ==> P k x`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN DISCH_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k2:num`) THEN
  EXISTS_TAC `k + k2:num` THEN ASM_MESON_TAC[LE_ADD; LE_ADDR]);;

(* ------------------------------------------------------------------------- *)
(* A point fixed by the (p EXP k)-th iterate is fixed by the (p EXP k')-th   *)
(* for k <= k'.                                                              *)
(* ------------------------------------------------------------------------- *)

let ITER_FIXPOINT_EXP_LE = prove
 (`!(f:A->A) x p k k'.
        ITER (p EXP k) f x = x /\ k <= k' ==> ITER (p EXP k') f x = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ITER_FIXPOINT_DIVIDES THEN
  EXISTS_TAC `p EXP k` THEN ASM_SIMP_TAC[DIVIDES_EXP_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an element killed by n are killed by n, and an element killed   *)
(* by p EXP m is killed by p EXP n for m <= n.                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_TORSION_POW = prove
 (`!(G:A group) x m n.
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> group_pow G (group_pow G x m) n = group_id G`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]);;

let GROUP_POW_TORSION_EXP_LE = prove
 (`!(G:A group) x p m n.
        x IN group_carrier G /\ group_pow G x (p EXP m) = group_id G /\
        m <= n
        ==> group_pow G x (p EXP n) = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  ASM_SIMP_TAC[EXP_ADD; GROUP_POW_MUL; GROUP_POW_ID]);;

(* ========================================================================= *)
(* An endomorphism that fixes the elements killed by p^2: its p-th iterate   *)
(* fixes an element x of p-power order exactly when it fixes x^p.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The powers of the quotient f(x) / x in an abelian group.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_DIV_SELF_POW = prove
 (`!(G:A group) f x n.
        abelian_group G /\ group_homomorphism (G,G) f /\
        x IN group_carrier G
        ==> group_pow G (group_div G (f x) x) n =
            group_div G (f (group_pow G x n)) (group_pow G x n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
               GROUP_INV_POW]);;

(* ------------------------------------------------------------------------- *)
(* If f fixes the elements killed by p and fixes x^p, then the p-th iterate  *)
(* of f fixes x.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_ITER_FIXED_FROM_POW = prove
 (`!(G:A group) p f x.
        abelian_group G /\ group_homomorphism (G,G) f /\
        (!z. z IN group_carrier G /\ group_pow G z p = group_id G
             ==> f z = z) /\
        x IN group_carrier G /\ f (group_pow G x p) = group_pow G x p
        ==> ITER p f x = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_div G ((f:A->A) x) x) p = group_id G`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_DIV_SELF_POW; GROUP_DIV_REFL;
                 GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) (group_div G (f x) x) = group_div G (f x) x`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `f:A->A`; `x:A`;
                 `group_div G ((f:A->A) x) x`]
    GROUP_HOMOMORPHISM_ITER_MUL_FIXED) THEN
  ASM_SIMP_TAC[GROUP_DIV; ABELIAN_GROUP_MUL_DIV_CANCEL] THEN
  DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* If f fixes the elements killed by p^2 and the p-th iterate of f fixes an  *)
(* element x of p-power order, then f fixes x^p. By induction on the order   *)
(* of x: f fixes x^(p^2), so y = f(x) / x is killed by p^2 and fixed by f,   *)
(* the p-th iterate of f sends x to x y^p, and so y^p = 1.                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_POW_FIXED_FROM_ITER = prove
 (`!(G:A group) p f.
        abelian_group G /\ group_homomorphism (G,G) f /\
        (!z. z IN group_carrier G /\ group_pow G z (p EXP 2) = group_id G
             ==> f z = z)
        ==> !m x. x IN group_carrier G /\
                  group_pow G x (p EXP m) = group_id G /\
                  ITER p f x = x
                  ==> f (group_pow G x p) = group_pow G x p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G ==> (f:A->A) z IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `x:A` THEN REWRITE_TAC[EXP] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `x:A = group_id G` SUBST1_TAC THENL
     [ASM_MESON_TAC[GROUP_POW_1]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_ID] THEN ASM_SMT_TAC[group_homomorphism];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_pow G (x:A) p`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `ITER p (f:A->A)`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) x IN group_carrier G /\
    f (group_pow G x p) IN group_carrier G /\
    group_div G (f x) x IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_DIV; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_div G ((f:A->A) x) x) (p EXP 2) = group_id G`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_DIV_SELF_POW; EXP_2; GROUP_POW_MUL;
                 GROUP_DIV_REFL; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) (group_div G (f x) x) = group_div G (f x) x`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `f:A->A`; `x:A`;
                 `group_div G ((f:A->A) x) x`]
    GROUP_HOMOMORPHISM_ITER_MUL_FIXED) THEN
  ASM_SIMP_TAC[GROUP_DIV; ABELIAN_GROUP_MUL_DIV_CANCEL] THEN
  DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_RID_EQ; GROUP_POW; GROUP_DIV] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_DIV_SELF_POW; GROUP_DIV_EQ_ID;
               GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The same for the (p EXP j)-th iterate: it fixes an element x of p-power   *)
(* order exactly when f fixes x^(p^j).                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_ITER_EXP_FIXED_POW = prove
 (`!(G:A group) p f.
        abelian_group G /\ group_homomorphism (G,G) f /\
        (!z. z IN group_carrier G /\ group_pow G z (p EXP 2) = group_id G
             ==> f z = z)
        ==> !j x. x IN group_carrier G /\
                  (?m. group_pow G x (p EXP m) = group_id G)
                  ==> (ITER (p EXP j) f x = x <=>
                       f (group_pow G x (p EXP j)) =
                       group_pow G x (p EXP j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[EXP; ITER_1; GROUP_POW_1]; ALL_TAC] THEN
  REWRITE_TAC[EXP; GSYM ITER_MUL] THEN ASM_SIMP_TAC[GROUP_POW_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_pow G (x:A) p`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW] THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[GROUP_POW_TORSION_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `p:num`; `ITER (p EXP j) (f:A->A)`]
      GROUP_HOMOMORPHISM_POW_FIXED_FROM_ITER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ITER_FIXPOINT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_ITER_FIXED_FROM_POW THEN
    EXISTS_TAC `G:A group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ITER_FIXPOINT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[EXP_2; GROUP_POW_MUL; GROUP_POW_ID]]);;

(* ========================================================================= *)
(* The fixed points of the iterates in the p-primary part.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the elements killed by p are finite in number and every element of     *)
(* p-power order is fixed by some (p EXP k)-th iterate of f, then from some  *)
(* k0 on the elements of p-power order fixed by the (p EXP (k + j))-th       *)
(* iterate are the p^j-th roots of those fixed by the (p EXP k)-th.          *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_FIXED_PRIMARY_ROOTS = prove
 (`!(G:A group) p f.
        abelian_group G /\ group_homomorphism (G,G) f /\
        FINITE {x | x IN group_carrier G /\ group_pow G x p = group_id G} /\
        (!x. x IN group_carrier G /\
             (?m. group_pow G x (p EXP m) = group_id G)
             ==> ?k. ITER (p EXP k) f x = x)
        ==> ?k0. !k j x.
                   k0 <= k /\ x IN group_carrier G /\
                   (?m. group_pow G x (p EXP m) = group_id G)
                   ==> (ITER (p EXP (k + j)) f x = x <=>
                        ITER (p EXP k) f (group_pow G x (p EXP j)) =
                        group_pow G x (p EXP j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\k x. ITER (p EXP k) (f:A->A) x = x`;
    `{x:A | x IN group_carrier G /\ group_pow G x p = group_id G}`]
   FINITE_MONOTONE_COMMON_INDEX) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1];
      MESON_TAC[ITER_FIXPOINT_EXP_LE]];
    DISCH_THEN(X_CHOOSE_TAC `k1:num`)] THEN
  EXISTS_TAC `SUC k1` THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `j:num`; `x:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G /\ group_pow G z (p EXP 2) = group_id G
        ==> ITER (p EXP k) (f:A->A) z = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC ITER_FIXPOINT_EXP_LE THEN EXISTS_TAC `SUC k1` THEN
    ASM_REWRITE_TAC[EXP; GSYM ITER_MUL] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_ITER_FIXED_FROM_POW THEN
    EXISTS_TAC `G:A group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW; GSYM EXP_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `ITER (p EXP k) (f:A->A)`]
    GROUP_HOMOMORPHISM_ITER_EXP_FIXED_POW) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ITERATE] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`; `x:A`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[ITER_MUL; EXP_ADD; MULT_AC]);;

(* ------------------------------------------------------------------------- *)
(* If moreover the sets of fixed points are finite, the elements killed by   *)
(* p^j lie between two of them: they are fixed by the (p EXP (k0 + j))-th    *)
(* iterate, and what that iterate fixes is killed by p^(e0 + j).             *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_FIXED_PRIMARY_SANDWICH = prove
 (`!(G:A group) p f.
        abelian_group G /\ group_homomorphism (G,G) f /\
        FINITE {x | x IN group_carrier G /\ group_pow G x p = group_id G} /\
        (!x. x IN group_carrier G /\
             (?m. group_pow G x (p EXP m) = group_id G)
             ==> ?k. ITER (p EXP k) f x = x) /\
        (!k. FINITE {x | x IN group_carrier G /\
                         (?m. group_pow G x (p EXP m) = group_id G) /\
                         ITER (p EXP k) f x = x})
        ==> ?k0 e0.
              !j. {x | x IN group_carrier G /\
                       group_pow G x (p EXP j) = group_id G} SUBSET
                  {x | x IN group_carrier G /\
                       (?m. group_pow G x (p EXP m) = group_id G) /\
                       ITER (p EXP (k0 + j)) f x = x} /\
                  {x | x IN group_carrier G /\
                       (?m. group_pow G x (p EXP m) = group_id G) /\
                       ITER (p EXP (k0 + j)) f x = x} SUBSET
                  {x | x IN group_carrier G /\
                       group_pow G x (p EXP (e0 + j)) = group_id G}`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab hom fw h2 fin" THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `f:A->A`]
    ABELIAN_GROUP_FIXED_PRIMARY_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` (LABEL_TAC "rt")) THEN
  MP_TAC(ISPECL
   [`\n (x:A). x IN group_carrier G /\
               group_pow G x (p EXP n) = group_id G`;
    `{x:A | x IN group_carrier G /\
            (?m. group_pow G x (p EXP m) = group_id G) /\
            ITER (p EXP k0) f x = x}`]
   FINITE_MONOTONE_COMMON_INDEX) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[]; MESON_TAC[GROUP_POW_TORSION_EXP_LE]];
    DISCH_THEN(X_CHOOSE_THEN `e0:num` (LABEL_TAC "ex"))] THEN
  MAP_EVERY EXISTS_TAC [`k0:num`; `e0:num`] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "rt" (MP_TAC o SPECL [`k0:num`; `j:num`; `x:A`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THENL
   [ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ITER_FIXPOINT THEN ASM_SMT_TAC[group_homomorphism];
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    REMOVE_THEN "ex" (MP_TAC o SPEC `group_pow G (x:A) (p EXP j)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN EXISTS_TAC `m:num` THEN
      ASM_SIMP_TAC[GROUP_POW_TORSION_POW];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[EXP_ADD] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL]]]);;

(* ========================================================================= *)
(* The growth of the torsion from the counts of the fixed points.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The upper half: if the elements of p-power order fixed by the             *)
(* (p EXP k)-th iterate are at most p^(d k + c) in number for every k, then  *)
(* the elements killed by p^e are finite in number, at most a constant       *)
(* times p^(d e).                                                            *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_TORSION_CARD_LE_FROM_FIXED_PRIMARY = prove
 (`!(G:A group) p f d c.
        abelian_group G /\ prime p /\ group_homomorphism (G,G) f /\
        (!x. x IN group_carrier G /\
             (?m. group_pow G x (p EXP m) = group_id G)
             ==> ?k. ITER (p EXP k) f x = x) /\
        (!k. FINITE {x | x IN group_carrier G /\
                         (?m. group_pow G x (p EXP m) = group_id G) /\
                         ITER (p EXP k) f x = x} /\
             CARD {x | x IN group_carrier G /\
                       (?m. group_pow G x (p EXP m) = group_id G) /\
                       ITER (p EXP k) f x = x} <= p EXP (d * k + c))
        ==> ?c2. !e. FINITE {x | x IN group_carrier G /\
                                 group_pow G x (p EXP e) = group_id G} /\
                     CARD {x | x IN group_carrier G /\
                               group_pow G x (p EXP e) = group_id G} <=
                     c2 * p EXP (d * e)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab pr hom h2 h1" THEN
  SUBGOAL_THEN
   `FINITE {x:A | x IN group_carrier G /\ group_pow G x p = group_id G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_TORSIONBY_FINITE_FROM_FIXED_PRIMARY THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `f:A->A`] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `f:A->A`]
    ABELIAN_GROUP_FIXED_PRIMARY_SANDWICH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` (X_CHOOSE_TAC `e0:num`)) THEN
  EXISTS_TAC `p EXP (d * k0 + c)` THEN X_GEN_TAC `e:num` THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:A->bool n.
        s SUBSET t /\ FINITE t /\ CARD t <= n
        ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC
   `{x:A | x IN group_carrier G /\
           (?m. group_pow G x (p EXP m) = group_id G) /\
           ITER (p EXP (k0 + e)) f x = x}` THEN
  ASM_REWRITE_TAC[GSYM EXP_ADD] THEN
  SUBGOAL_THEN `(d * k0 + c) + d * e = d * (k0 + e) + c` SUBST1_TAC THENL
   [ARITH_TAC; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lower half: if the elements killed by p are finite in number and the  *)
(* elements of p-power order fixed by the (p EXP k)-th iterate are finite in *)
(* number, at least p^(d k + c), for every k, then the elements killed by    *)
(* p^e are finite in number, at least p^(d e) divided by a constant. (With   *)
(* infinitely many elements killed by p the lower bounds for the fixed       *)
(* points alone say nothing: an infinite-dimensional vector space over the   *)
(* field with p elements with a locally nilpotent endomorphism f - 1 whose   *)
(* kernel is finite has finite sets of fixed points of unbounded size.)      *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_TORSION_CARD_GE_FROM_FIXED_PRIMARY = prove
 (`!(G:A group) p f d c.
        abelian_group G /\ group_homomorphism (G,G) f /\
        FINITE {x | x IN group_carrier G /\ group_pow G x p = group_id G} /\
        (!x. x IN group_carrier G /\
             (?m. group_pow G x (p EXP m) = group_id G)
             ==> ?k. ITER (p EXP k) f x = x) /\
        (!k. FINITE {x | x IN group_carrier G /\
                         (?m. group_pow G x (p EXP m) = group_id G) /\
                         ITER (p EXP k) f x = x} /\
             p EXP (d * k + c) <=
             CARD {x | x IN group_carrier G /\
                       (?m. group_pow G x (p EXP m) = group_id G) /\
                       ITER (p EXP k) f x = x})
        ==> ?c1. ~(c1 = 0) /\
                 !e. FINITE {x | x IN group_carrier G /\
                                 group_pow G x (p EXP e) = group_id G} /\
                     p EXP (d * e) <=
                     c1 * CARD {x | x IN group_carrier G /\
                                    group_pow G x (p EXP e) = group_id G}`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab hom fw h2 h1" THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `f:A->A`]
    ABELIAN_GROUP_FIXED_PRIMARY_SANDWICH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `e0:num`
    (LABEL_TAC "sw"))) THEN
  EXISTS_TAC `p EXP (d * e0) + 1` THEN REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  X_GEN_TAC `e:num` THEN
  SUBGOAL_THEN
   `FINITE {x:A | x IN group_carrier G /\
                  group_pow G x (p EXP e) = group_id G}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x:A | x IN group_carrier G /\
             (?m. group_pow G x (p EXP m) = group_id G) /\
             ITER (p EXP (k0 + e)) f x = x}` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `1 <= CARD {x:A | x IN group_carrier G /\
                     group_pow G x (p EXP e) = group_id G}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `group_id G:A` THEN REWRITE_TAC[GROUP_ID; GROUP_POW_ID];
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `1 * 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_ZERO] THEN COND_CASES_TAC THEN ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `e0 <= e:num` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [LEFT_ADD_DISTRIB] THEN
    GEN_REWRITE_TAC LAND_CONV [EXP_ADD] THEN
    MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p EXP (d * (k0 + j) + c)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_EXP] THEN DISJ2_TAC THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD {x:A | x IN group_carrier G /\
                  (?m. group_pow G x (p EXP m) = group_id G) /\
                  ITER (p EXP (k0 + j)) f x = x}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `p EXP (d * e0) * 1` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; LE_EXP; LE_MULT_LCANCEL] THEN
      UNDISCH_TAC `~(e0 <= e:num)` THEN ARITH_TAC;
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Both halves from the exact counts: if every element of p-power order is   *)
(* fixed by some (p EXP k)-th iterate of f and exactly p^(d k + c) elements  *)
(* of p-power order are fixed by the (p EXP k)-th iterate, for every k, then *)
(* the number of the elements killed by p^e is p^(d e) up to constant        *)
(* factors.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_TORSION_GROWTH_FROM_FIXED_PRIMARY = prove
 (`!(G:A group) p f d c.
        abelian_group G /\ prime p /\ group_homomorphism (G,G) f /\
        (!x. x IN group_carrier G /\
             (?m. group_pow G x (p EXP m) = group_id G)
             ==> ?k. ITER (p EXP k) f x = x) /\
        (!k. {x | x IN group_carrier G /\
                  (?m. group_pow G x (p EXP m) = group_id G) /\
                  ITER (p EXP k) f x = x}
             HAS_SIZE p EXP (d * k + c))
        ==> (?c2. !e. FINITE {x | x IN group_carrier G /\
                                  group_pow G x (p EXP e) = group_id G} /\
                      CARD {x | x IN group_carrier G /\
                                group_pow G x (p EXP e) = group_id G} <=
                      c2 * p EXP (d * e)) /\
            (?c1. ~(c1 = 0) /\
                  !e. p EXP (d * e) <=
                      c1 * CARD {x | x IN group_carrier G /\
                                     group_pow G x (p EXP e) =
                                     group_id G})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  INTRO_TAC "ab pr hom h2 h1" THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `f:A->A`; `d:num`; `c:num`]
    ABELIAN_GROUP_TORSION_CARD_LE_FROM_FIXED_PRIMARY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:num` (LABEL_TAC "up")) THEN
  CONJ_TAC THENL [EXISTS_TAC `c2:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `f:A->A`; `d:num`; `c:num`]
    ABELIAN_GROUP_TORSION_CARD_GE_FROM_FIXED_PRIMARY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LE_REFL] THEN
    REMOVE_THEN "up" (MP_TAC o CONJUNCT1 o SPEC `1`) THEN
    REWRITE_TAC[EXP_1];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same with the counts known from some k0 on only: the set fixed by     *)
(* the (p EXP (k0 + k))-th iterate has p^(d k + c) elements for every k.     *)
(* (Apply the theorem to the (p EXP k0)-th iterate of f.)                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_torsion_growth_saved_interface;;
type_invention_error := mg_torsion_growth_saved_tie;;
