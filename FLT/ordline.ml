(* ========================================================================= *)
(* Lemmas for the local invariant of an ordinary line at p. The setting at p *)
(* is the local one, as in FLT/unitkummerflat.ml: c is algebraically closed  *)
(* and algebraic over Q_p along h, g is a nonarchimedean absolute value on c *)
(* whose unit ball is the integral closure of Z_p, Gc =                      *)
(* galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p), and *)
(* t in Gc is an inertia element when g(t y - y) < 1 whenever g y <= 1.      *)
(*                                                                           *)
(* The other local lemmas and tactics of a proof (K3_LOCAL_*, K3_*_TAC) are  *)
(* local lets, repeated in each proof that uses them, so only the 6          *)
(* theorems are bound.                                                       *)
(*                                                                           *)
(* needs FLT/levelbounds.ml and FLT/unitkummerflat.ml (it brings             *)
(* FLT/inertiakummer.ml). No definitions, no constants.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/levelbounds.ml";;
needs "FLT/unitkummerflat.ml";;

(* ------------------------------------------------------------------------- *)
(* Kummer-data algebra and the DVR lemma.                                    *)
(* ------------------------------------------------------------------------- *)

(* In a local noetherian PID l that is not a field (a DVR), a nonzero a      *)
(* cancels up to a fixed loss d of m-adic order: a y IN m^(M + d) gives y IN *)
(* m^M (the DVR lemma).                                                      *)

let PID_LOCAL_IDEAL_POW_CANCEL = prove
 (`!(l:L ring) (m:L->bool) (a:L).
        PID l /\ local_ring l /\ ~field l /\ noetherian_ring l /\
        maximal_ideal l m /\ a IN ring_carrier l /\ ~(a = ring_0 l)
        ==> ?d:num. !(M:num) (y:L).
                y IN ring_carrier l /\
                ring_mul l a y IN ideal_pow l m (M + d)
                ==> y IN ideal_pow l m M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?pu:L. pu IN ring_carrier l /\ ideal_generated l {pu} = m`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `m:L->bool` o CONJUNCT2 o
      GEN_REWRITE_RULE I [PID]) THEN
    REWRITE_TAC[principal_ideal] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(pu:L = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~field(l:L ring)` THEN
    REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
    ASM_MESON_TAC[IDEAL_GENERATED_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n:num. ~((a:L) IN ideal_pow l m n)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
      KRULL_INTERSECTION_RING_LOCAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
    REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN
  SUBGOAL_THEN `ring_divides l (a:L) (ring_pow l pu n)` MP_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `a:L`; `ring_pow l (pu:L) n`]
      PID_LOCAL_RING_DIVIDES_TOTAL) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((a:L) IN ideal_pow l m n)` THEN
    EXPAND_TAC "m" THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:L` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `y:L`] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_mul l (a:L) y IN ideal_pow l m (M + n)` THEN
  EXPAND_TAC "m" THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:L` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  EXISTS_TAC `ring_mul l (w:L) z` THEN ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:L ring`; `ring_pow l (pu:L) n`] THEN
  SUBGOAL_THEN `integral_domain(l:L ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (a:A) w y z pm pn.
      a IN ring_carrier r /\ w IN ring_carrier r /\ y IN ring_carrier r /\
      z IN ring_carrier r /\ pm IN ring_carrier r /\ pn IN ring_carrier r /\
      pn = ring_mul r a w /\ ring_mul r a y = ring_mul r (ring_mul r pm pn) z
      ==> ring_mul r pn y =
          ring_mul r pn (ring_mul r pm (ring_mul r w z))`) THEN
  EXISTS_TAC `a:L` THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_POW_ADD]);;

(* Kummer data in the setting of FLT/inertiakummer.ml, for a finite ring A   *)
(* with p^N = 0 and zeta of order p^N: a cocycle cc on Gc that vanishes on   *)
(* the inertia elements of an open subgroup has Kummer data (b_i, nn_i, u_i, *)
(* a_i): cc t = sum k_i a_i when t(b_i) = zeta^k_i b_i, b_i^(p^N) = p^nn_i   *)
(* u_i, u_i inertia-fixed units                                              *)
(* (PADIC_INERTIA_COCYCLE_KUMMER_DECOMPOSITION); the valuation sum sum nn_i  *)
(* a_i does not depend on the data (PADIC_INERTIA_KUMMER_VALUATION_UNIQUE);  *)
(* data add, map along ring homomorphisms and scale; a zero valuation sum    *)
(* gives unit radicands x_i^(p^N) = u_i (PADIC_INERTIA_COCYCLE_UNIT_KUMMER). *)

let PADIC_INERTIA_KUMMER_DATA_LINEAR = prove
 (`!p (c:C ring) h g N (zeta:C).
  prime p /\ algebraically_closed_field c /\
  algebraic_extension(padic_number_field p,c) h /\
  nonarchimedean_absolute_value c g /\
  (!x. x IN ring_carrier c
       ==> (g x <= &1 <=>
            integral_element (padic_integer_ring p,c)
             (h o padic_integer_inclusion p) x)) /\
  zeta IN ring_carrier c /\ ring_order c zeta = p EXP N
  ==> (!(A:R ring) (cc:(C->C)->R) U.
         FINITE(ring_carrier A) /\ ring_of_num A (p EXP N) = ring_0 A /\
         (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1)
              ==> cc t IN ring_carrier A) /\
         (!s t e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (s y) y) < &1) /\
                  t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  (!z. z IN ring_carrier c /\
                       ring_pow c z (p EXP N) = ring_1 c
                       ==> s z = ring_pow c z e)
                  ==> cc(group_mul (galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) s t) =
                      ring_add A (cc s)
                        (ring_mul A (ring_of_num A e) (cc t))) /\
         U subgroup_of galois_group(padic_integer_ring p,c)
                         (h o padic_integer_inclusion p) /\
         open_in (krull_topology(padic_integer_ring p,c)
                    (h o padic_integer_inclusion p)) U /\
         (!t. t IN U /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1)
              ==> cc t = ring_0 A)
         ==> ?n (b:num->C) (nn:num->num) (u:num->C) (a:num->R).
               (!i. 1 <= i /\ i <= n
                    ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                        g(u i) = &1 /\
                        (!t. t IN group_carrier
                                   (galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                             (!y. y IN ring_carrier c /\ g y <= &1
                                  ==> g(ring_sub c (t y) y) < &1)
                             ==> t(u i) = u i) /\
                        ring_pow c (b i) (p EXP N) =
                        ring_mul c (ring_pow c (ring_of_num c p) (nn i))
                                   (u i) /\
                        a i IN ring_carrier A) /\
               (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      (!i. 1 <= i /\ i <= n
                           ==> t(b i) =
                               ring_mul c (ring_pow c zeta (k i)) (b i))
                      ==> cc t = ring_sum A (1..n)
                                   (\i. ring_mul A (ring_of_num A (k i))
                                                   (a i)))) /\
      (!(A:R ring) (cc:(C->C)->R) n (b:num->C) (nn:num->num) (u:num->C)
        (a:num->R) n' (b':num->C) (nn':num->num) (u':num->C) (a':num->R).
         FINITE(ring_carrier A) /\ ring_of_num A (p EXP N) = ring_0 A /\
         (!i. 1 <= i /\ i <= n
              ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                  g(u i) = &1 /\
                  (!t. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1)
                       ==> t(u i) = u i) /\
                  ring_pow c (b i) (p EXP N) =
                  ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                  a i IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!i. 1 <= i /\ i <= n
                     ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                ==> cc t = ring_sum A (1..n)
                             (\i. ring_mul A (ring_of_num A (k i)) (a i))) /\
         (!j. 1 <= j /\ j <= n'
              ==> b' j IN ring_carrier c /\ u' j IN ring_carrier c /\
                  g(u' j) = &1 /\
                  (!t. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1)
                       ==> t(u' j) = u' j) /\
                  ring_pow c (b' j) (p EXP N) =
                  ring_mul c (ring_pow c (ring_of_num c p) (nn' j)) (u' j) /\
                  a' j IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!j. 1 <= j /\ j <= n'
                     ==> t(b' j) = ring_mul c (ring_pow c zeta (k j)) (b' j))
                ==> cc t = ring_sum A (1..n')
                             (\j. ring_mul A (ring_of_num A (k j)) (a' j)))
         ==> ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (nn i)) (a i)) =
             ring_sum A (1..n')
               (\j. ring_mul A (ring_of_num A (nn' j)) (a' j))) /\
      (!(A:R ring) (cc:(C->C)->R) (cc':(C->C)->R) n (b:num->C)
        (nn:num->num) (u:num->C) (a:num->R) n' (b':num->C) (nn':num->num)
        (u':num->C) (a':num->R).
         (!i. 1 <= i /\ i <= n
              ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                  g(u i) = &1 /\
                  (!t. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1)
                       ==> t(u i) = u i) /\
                  ring_pow c (b i) (p EXP N) =
                  ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                  a i IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!i. 1 <= i /\ i <= n
                     ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                ==> cc t = ring_sum A (1..n)
                             (\i. ring_mul A (ring_of_num A (k i)) (a i))) /\
         (!j. 1 <= j /\ j <= n'
              ==> b' j IN ring_carrier c /\ u' j IN ring_carrier c /\
                  g(u' j) = &1 /\
                  (!t. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1)
                       ==> t(u' j) = u' j) /\
                  ring_pow c (b' j) (p EXP N) =
                  ring_mul c (ring_pow c (ring_of_num c p) (nn' j)) (u' j) /\
                  a' j IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!j. 1 <= j /\ j <= n'
                     ==> t(b' j) = ring_mul c (ring_pow c zeta (k j)) (b' j))
                ==> cc' t = ring_sum A (1..n')
                              (\j. ring_mul A (ring_of_num A (k j)) (a' j)))
         ==> ?m (b'':num->C) (nn'':num->num) (u'':num->C) (a'':num->R).
               (!i. 1 <= i /\ i <= m
                    ==> b'' i IN ring_carrier c /\ u'' i IN ring_carrier c /\
                        g(u'' i) = &1 /\
                        (!t. t IN group_carrier
                                   (galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                             (!y. y IN ring_carrier c /\ g y <= &1
                                  ==> g(ring_sub c (t y) y) < &1)
                             ==> t(u'' i) = u'' i) /\
                        ring_pow c (b'' i) (p EXP N) =
                        ring_mul c (ring_pow c (ring_of_num c p) (nn'' i))
                                   (u'' i) /\
                        a'' i IN ring_carrier A) /\
               (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      (!i. 1 <= i /\ i <= m
                           ==> t(b'' i) =
                               ring_mul c (ring_pow c zeta (k i)) (b'' i))
                      ==> ring_add A (cc t) (cc' t) =
                          ring_sum A (1..m)
                            (\i. ring_mul A (ring_of_num A (k i))
                                            (a'' i))) /\
               ring_sum A (1..m)
                 (\i. ring_mul A (ring_of_num A (nn'' i)) (a'' i)) =
               ring_add A
                 (ring_sum A (1..n)
                    (\i. ring_mul A (ring_of_num A (nn i)) (a i)))
                 (ring_sum A (1..n')
                    (\j. ring_mul A (ring_of_num A (nn' j)) (a' j)))) /\
      (!(A:R ring) (A':S ring) (f:R->S) (cc:(C->C)->R) n (b:num->C)
        (nn:num->num) (u:num->C) (a:num->R).
         ring_homomorphism(A,A') f /\
         (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!i. 1 <= i /\ i <= n
                     ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                ==> cc t = ring_sum A (1..n)
                             (\i. ring_mul A (ring_of_num A (k i)) (a i)))
         ==> (!i. 1 <= i /\ i <= n ==> f(a i) IN ring_carrier A') /\
             (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    (!i. 1 <= i /\ i <= n
                         ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                    ==> f(cc t) = ring_sum A' (1..n)
                                    (\i. ring_mul A' (ring_of_num A' (k i))
                                                     (f(a i)))) /\
             ring_sum A' (1..n)
               (\i. ring_mul A' (ring_of_num A' (nn i)) (f(a i))) =
             f(ring_sum A (1..n)
                 (\i. ring_mul A (ring_of_num A (nn i)) (a i)))) /\
      (!(A:R ring) (r:R) (cc:(C->C)->R) n (b:num->C) (nn:num->num)
        (a:num->R).
         r IN ring_carrier A /\
         (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!i. 1 <= i /\ i <= n
                     ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                ==> cc t = ring_sum A (1..n)
                             (\i. ring_mul A (ring_of_num A (k i)) (a i)))
         ==> (!i. 1 <= i /\ i <= n ==> ring_mul A r (a i) IN ring_carrier A) /\
             (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    (!i. 1 <= i /\ i <= n
                         ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                    ==> ring_mul A r (cc t) =
                        ring_sum A (1..n)
                          (\i. ring_mul A (ring_of_num A (k i))
                                          (ring_mul A r (a i)))) /\
             ring_sum A (1..n)
               (\i. ring_mul A (ring_of_num A (nn i)) (ring_mul A r (a i))) =
             ring_mul A r
               (ring_sum A (1..n)
                  (\i. ring_mul A (ring_of_num A (nn i)) (a i)))) /\
      (!(A:R ring) (cc:(C->C)->R) n (b:num->C) (nn:num->num) (u:num->C)
        (a:num->R).
         (!i. 1 <= i /\ i <= n
              ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                  ring_pow c (b i) (p EXP N) =
                  ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                  a i IN ring_carrier A) /\
         (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                (!i. 1 <= i /\ i <= n
                     ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                ==> cc t = ring_sum A (1..n)
                             (\i. ring_mul A (ring_of_num A (k i)) (a i))) /\
         ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (nn i)) (a i)) =
         ring_0 A
         ==> ?x:num->C.
               (!i. 1 <= i /\ i <= n
                    ==> x i IN ring_carrier c /\
                        ring_pow c (x i) (p EXP N) = u i) /\
               (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      (!i. 1 <= i /\ i <= n
                           ==> t(x i) =
                               ring_mul c (ring_pow c zeta (k i)) (x i))
                      ==> cc t = ring_sum A (1..n)
                                   (\i. ring_mul A (ring_of_num A (k i))
                                                   (a i))))`,
  let K3_LOCAL_K0 = prove
   (`!(A:R ring) n (a:num->R) (k:num->num).
          (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier A)
          ==> group_sum (ring_additive_group A) (1..n)
                (\i. group_pow (ring_additive_group A) (a i) (k i)) =
              ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (k i)) (a i))`,
    REPEAT STRIP_TAC THEN
    SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[IN_NUMSEG; GROUP_POW_RING_ADDITIVE_GROUP]) in
  let K3_LOCAL_K2 = prove
   (`!(A:R ring) n n' (f1:num->R) f2.
          (!i. 1 <= i /\ i <= n ==> f1 i IN ring_carrier A) /\
          (!j. 1 <= j /\ j <= n' ==> f2 j IN ring_carrier A)
          ==> ring_sum A (1..n+n') (\j. if j <= n then f1 j else f2(j - n)) =
              ring_add A (ring_sum A (1..n) f1) (ring_sum A (1..n') f2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group(A:R ring)`; `n:num`; `n':num`;
                   `f1:num->R`; `f2:num->R`] GROUP_SUM_NUMSEG_CONCAT) THEN
    ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                 GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG]) in
  let K3_LOCAL_K3 = prove
   (`!(A:R ring) (A':S ring) (f:R->S) n (a:num->R) (k:num->num).
          ring_homomorphism(A,A') f /\
          (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier A)
          ==> f(ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (k i)) (a i)))
            =
              ring_sum A' (1..n)
                (\i. ring_mul A' (ring_of_num A' (k i)) (f(a i)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`A:R ring`; `A':S ring`; `f:R->S`; `1..n`;
                   `\i. ring_of_num (A:R ring) ((k:num->num) i)`;
                   `a:num->R`] RING_HOMOMORPHISM_SUM_MUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]))
      in
  let K3_LOCAL_K4 = prove
   (`!(A:R ring) r n (a:num->R) (k:num->num).
          r IN ring_carrier A /\
          (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier A)
          ==> ring_mul A r
                (ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (k i)) (a i)))
                  =
              ring_sum A (1..n)
                (\i. ring_mul A (ring_of_num A (k i)) (ring_mul A r (a i)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`A:R ring`;
                   `\i. ring_mul (A:R ring) (ring_of_num A ((k:num->num) i))
                                            ((a:num->R) i)`;
                   `r:R`; `1..n`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL; RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (q:A ring) x (ring_mul q y z) =
      ring_mul q y (ring_mul q x z)`) THEN
    ASM_SIMP_TAC[RING_OF_NUM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `ring_additive_group(A:R ring)`; `N:num`;
                   `zeta:C`; `cc:(C->C)->R`; `U:(C->C)->bool`]
      PADIC_INERTIA_COCYCLE_KUMMER_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP; RING_MUL_LZERO] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[K3_LOCAL_K0] THEN DISCH_THEN ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `ring_additive_group(A:R ring)`; `N:num`;
                   `zeta:C`; `cc:(C->C)->R`; `n:num`; `b:num->C`;
                   `nn:num->num`; `u:num->C`; `a:num->R`; `n':num`;
                   `b':num->C`; `nn':num->num`; `u':num->C`; `a':num->R`]
      PADIC_INERTIA_KUMMER_VALUATION_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                   K3_LOCAL_K0; GROUP_POW_RING_ADDITIVE_GROUP;
                   RING_MUL_LZERO] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; K3_LOCAL_K0]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2
      (LABEL_TAC "kd1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
      (LABEL_TAC "kd2")))) THEN
    EXISTS_TAC `n + n':num` THEN
    EXISTS_TAC `\i. if i <= n then (b:num->C) i else (b':num->C)(i - n)` THEN
    EXISTS_TAC
     `\i. if i <= n then (nn:num->num) i else (nn':num->num)(i - n)` THEN
    EXISTS_TAC `\i. if i <= n then (u:num->C) i else (u':num->C)(i - n)` THEN
    EXISTS_TAC `\i. if i <= n then (a:num->R) i else (a':num->R)(i - n)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THENL
       [USE_THEN "h1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "h2" MATCH_MP_TAC THEN ASM_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "rc"))) THEN
      SUBGOAL_THEN
       `(cc:(C->C)->R) t =
        ring_sum A (1..n)
          (\i. ring_mul A (ring_of_num A ((k:num->num) i)) ((a:num->R) i))`
      SUBST1_TAC THENL
       [USE_THEN "kd1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        USE_THEN "rc" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(cc':(C->C)->R) t =
        ring_sum A (1..n')
          (\j. ring_mul A (ring_of_num A ((k:num->num) (n + j)))
                          ((a':num->R) j))`
      SUBST1_TAC THENL
       [USE_THEN "kd2" (MP_TAC o SPECL [`t:C->C`; `\j. (k:num->num) (n + j)`])
        THEN REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
        USE_THEN "rc" (MP_TAC o SPEC `n + j:num`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `~(n + j <= n:num)` (fun th -> REWRITE_TAC[th; ADD_SUB2])
        THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`A:R ring`; `n:num`; `n':num`;
        `\i. ring_mul (A:R ring) (ring_of_num A ((k:num->num) i))
                                 ((a:num->R) i)`;
        `\j. ring_mul (A:R ring) (ring_of_num A ((k:num->num) (n + j)))
                                 ((a':num->R) j)`] K3_LOCAL_K2) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THENL
         [USE_THEN "h1" (MP_TAC o SPEC `i:num`);
          USE_THEN "h2" (MP_TAC o SPEC `j:num`)] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `n + (i - n) = i:num` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC;
      MP_TAC(ISPECL
       [`A:R ring`; `n:num`; `n':num`;
        `\i. ring_mul (A:R ring) (ring_of_num A ((nn:num->num) i))
                                 ((a:num->R) i)`;
        `\j. ring_mul (A:R ring) (ring_of_num A ((nn':num->num) j))
                                 ((a':num->R) j)`] K3_LOCAL_K2) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THENL
         [USE_THEN "h1" (MP_TAC o SPEC `i:num`);
          USE_THEN "h2" (MP_TAC o SPEC `j:num`)] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "kd"))) THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= n ==> (f:R->S)((a:num->R) i) IN ring_carrier A'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `A:R ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`] THEN STRIP_TAC THEN
      USE_THEN "kd" (MP_TAC o SPECL [`t:C->C`; `k:num->num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC K3_LOCAL_K3 THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC K3_LOCAL_K3 THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "kd"))) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`] THEN STRIP_TAC THEN
      USE_THEN "kd" (MP_TAC o SPECL [`t:C->C`; `k:num->num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC K3_LOCAL_K4 THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC K3_LOCAL_K4 THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `ring_additive_group(A:R ring)`; `N:num`;
                   `zeta:C`; `cc:(C->C)->R`; `n:num`; `b:num->C`;
                   `nn:num->num`; `u:num->C`; `a:num->R`]
      PADIC_INERTIA_COCYCLE_UNIT_KUMMER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                   K3_LOCAL_K0] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP; K3_LOCAL_K0] THEN
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Frames of 2-dimensional representations with a stable line.               *)
(* ------------------------------------------------------------------------- *)

(* Over any ring A, a 2-dimensional representation rh of G with a unimodular *)
(* frame (e1, e2) whose line A e1 is stable is upper triangular in that      *)
(* frame: unit characters chi1, chi2 and a corner cc with the cocycle        *)
(* identities (the alignment lemma).                                         *)

let MATRIX_ACTION_LINE_FRAME_2 = prove
 (`!(G:E group) (A:R ring) (rh:E->R^2^2) (e1:num->R) (e2:num->R).
        group_homomorphism (G,general_linear_group A) rh /\
        e1 IN group_carrier(FST(free_module A {j:num | j < 2})) /\
        e2 IN group_carrier(FST(free_module A {j:num | j < 2})) /\
        ring_unit A (ring_sub A (ring_mul A (e1 0) (e2 1))
                                (ring_mul A (e1 1) (e2 0))) /\
        (!s. s IN group_carrier G
             ==> ?z. z IN ring_carrier A /\
                     matrix_action A rh s e1 =
                     SND(free_module A {j:num | j < 2}) z e1)
        ==> ?(chi1:E->R) (chi2:E->R) (cc:E->R).
              (!s. s IN group_carrier G
                   ==> chi1 s IN ring_carrier A /\
                       chi2 s IN ring_carrier A /\
                       cc s IN ring_carrier A /\
                       ring_unit A (chi1 s) /\ ring_unit A (chi2 s) /\
                       matrix_action A rh s e1 =
                       SND(free_module A {j:num | j < 2}) (chi1 s) e1 /\
                       matrix_action A rh s e2 =
                       group_mul (FST(free_module A {j:num | j < 2}))
                         (SND(free_module A {j:num | j < 2}) (cc s) e1)
                         (SND(free_module A {j:num | j < 2}) (chi2 s) e2) /\
                       ring_mul A (chi1 s) (chi2 s) =
                       ring_matrix_det A (rh s)) /\
              (!s t. s IN group_carrier G /\ t IN group_carrier G
                     ==> chi1(group_mul G s t) =
                         ring_mul A (chi1 s) (chi1 t) /\
                         chi2(group_mul G s t) =
                         ring_mul A (chi2 s) (chi2 t) /\
                         cc(group_mul G s t) =
                         ring_add A (ring_mul A (chi1 s) (cc t))
                                    (ring_mul A (cc s) (chi2 t))) /\
              (!s z. s IN group_carrier G /\ z IN ring_carrier A /\
                     (!v. v IN group_carrier(FST(free_module A
                                                  {j:num | j < 2}))
                          ==> ?c. c IN ring_carrier A /\
                                  matrix_action A rh s v =
                                  group_mul (FST(free_module A
                                                  {j:num | j < 2}))
                                    (SND(free_module A {j:num | j < 2}) z v)
                                    (SND(free_module A {j:num | j < 2}) c
                                       e1))
                     ==> chi2 s = z)`,
  let K3_RING_HYP_TAC thl =
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC thl)) in
  let K3_LOCAL_F0 = prove
   (`!(A:R ring) (v:num->R).
          v IN group_carrier(FST(free_module A {j:num | j < 2}))
          ==> v 0 IN ring_carrier A /\ v 1 IN ring_carrier A`,
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[ARITH]) in
  let K3_LOCAL_F1 = prove
   (`!(u:num->R) v.
          EXTENSIONAL {j:num | j < 2} u /\ EXTENSIONAL {j:num | j < 2} v
          ==> (u = v <=> u 0 = v 0 /\ u 1 = v 1)`,
    REWRITE_TAC[GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
                 IN_EXTENSIONAL; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < 2` THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
       (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]) in
  let K3_LOCAL_F2 = prove
   (`!(A:R ring) z (u:num->R) v.
          EXTENSIONAL {j:num | j < 2}
            (SND(free_module A {j:num | j < 2}) z v) /\
          EXTENSIONAL {j:num | j < 2}
            (group_mul (FST(free_module A {j:num | j < 2})) u v) /\
          SND(free_module A {j:num | j < 2}) z v 0 = ring_mul A z (v 0) /\
          SND(free_module A {j:num | j < 2}) z v 1 = ring_mul A z (v 1) /\
          group_mul (FST(free_module A {j:num | j < 2})) u v 0 =
          ring_add A (u 0) (v 0) /\
          group_mul (FST(free_module A {j:num | j < 2})) u v 1 =
          ring_add A (u 1) (v 1)`,
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH]) in
  let K3_LOCAL_F4 = prove
   (`!(A:R ring) (rh:E->R^2^2) s (v:num->R).
          EXTENSIONAL {j:num | j < 2} (matrix_action A rh s v) /\
          matrix_action A rh s v 0 IN ring_carrier A /\
          matrix_action A rh s v 1 IN ring_carrier A`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`; `v:num->R`]
      MATRIX_ACTION_IN_FREE_MODULE) THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; DIMINDEX_2] THEN
    SIMP_TAC[ARITH]) in
  let K3_LOCAL_F5 = prove
   (`!(A:R ring) (m:R^2^2).
          ring_matrix A m
          ==> (m$1$1 IN ring_carrier A /\ m$1$2 IN ring_carrier A /\
               m$2$1 IN ring_carrier A /\ m$2$2 IN ring_carrier A) /\
              ring_matrix_det A m =
              ring_sub A (ring_mul A (m$1$1) (m$2$2))
                         (ring_mul A (m$1$2) (m$2$1))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_MAT2_EXPAND]) THEN
    REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]) in
  let K3_LOCAL_F3 = prove
   (`!(A:R ring) (rh:E->R^2^2) s (v:num->R).
          ring_matrix A (rh s) /\
          v 0 IN ring_carrier A /\ v 1 IN ring_carrier A
          ==> matrix_action A rh s v 0 =
              ring_add A (ring_mul A ((rh s)$1$1) (v 0))
                         (ring_mul A ((rh s)$1$2) (v 1)) /\
              matrix_action A rh s v 1 =
              ring_add A (ring_mul A ((rh s)$2$1) (v 0))
                         (ring_mul A ((rh s)$2$2) (v 1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5) THEN
    SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "line"))))) THEN
  SUBGOAL_THEN
   `(e1:num->R) 0 IN ring_carrier A /\ e1 1 IN ring_carrier A /\
    (e2:num->R) 0 IN ring_carrier A /\ e2 1 IN ring_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[K3_LOCAL_F0]; ALL_TAC] THEN
  ABBREV_TAC
   `di = ring_inv (A:R ring)
          (ring_sub A (ring_mul A ((e1:num->R) 0) ((e2:num->R) 1))
                      (ring_mul A (e1 1) (e2 0)))` THEN
  SUBGOAL_THEN `(di:R) IN ring_carrier A` ASSUME_TAC THENL
   [EXPAND_TAC "di" THEN MATCH_MP_TAC RING_INV THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul A (di:R)
      (ring_sub A (ring_mul A ((e1:num->R) 0) ((e2:num->R) 1))
                  (ring_mul A (e1 1) (e2 0))) = ring_1 A`
  (LABEL_TAC "di1") THENL
   [EXPAND_TAC "di" THEN MATCH_MP_TAC RING_MUL_LINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> ring_matrix A ((rh:E->R^2^2) s) /\
            ring_unit A (ring_matrix_det A (rh s))`
  (LABEL_TAC "mat") THENL
   [UNDISCH_TAC
     `group_homomorphism (G,general_linear_group A) (rh:E->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t (v:num->R).
        s IN group_carrier G /\ t IN group_carrier G /\
        v IN group_carrier(FST(free_module (A:R ring) {j:num | j < 2}))
        ==> matrix_action A (rh:E->R^2^2) (group_mul G s t) v =
            matrix_action A rh s (matrix_action A rh t v)`
  (LABEL_TAC "act") THENL
   [MP_TAC(ISPECL [`A:R ring`; `G:E group`; `rh:E->R^2^2`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[group_module; group_action; DIMINDEX_2] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> ?z. z IN ring_carrier A /\
                matrix_action A (rh:E->R^2^2) s e1 0 =
                ring_mul A z ((e1:num->R) 0) /\
                matrix_action A rh s e1 1 = ring_mul A z (e1 1)`
  (LABEL_TAC "linec") THENL
   [X_GEN_TAC `s:E` THEN DISCH_TAC THEN
    REMOVE_THEN "line" (MP_TAC o SPEC `s:E`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:R` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[K3_LOCAL_F2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(chi1:E->R) (chi2:E->R) (cc:E->R).
      !s. s IN group_carrier G
          ==> chi1 s IN ring_carrier A /\ chi2 s IN ring_carrier A /\
              cc s IN ring_carrier A /\
              matrix_action A (rh:E->R^2^2) s e1 0 =
              ring_mul A (chi1 s) ((e1:num->R) 0) /\
              matrix_action A rh s e1 1 = ring_mul A (chi1 s) (e1 1) /\
              matrix_action A rh s e2 0 =
              ring_add A (ring_mul A (cc s) (e1 0))
                         (ring_mul A (chi2 s) ((e2:num->R) 0)) /\
              matrix_action A rh s e2 1 =
              ring_add A (ring_mul A (cc s) (e1 1))
                         (ring_mul A (chi2 s) (e2 1))`
  (X_CHOOSE_THEN `chi1:E->R` (X_CHOOSE_THEN `chi2:E->R`
    (X_CHOOSE_THEN `cc:E->R` (LABEL_TAC "co")))) THENL
   [EXISTS_TAC
     `\s. ring_mul (A:R ring) di
            (ring_sub A
              (ring_mul A (matrix_action A (rh:E->R^2^2) s (e1:num->R) 0)
                          ((e2:num->R) 1))
              (ring_mul A (matrix_action A rh s e1 1) (e2 0)))` THEN
    EXISTS_TAC
     `\s. ring_mul (A:R ring) di
            (ring_sub A
              (ring_mul A ((e1:num->R) 0)
                          (matrix_action A (rh:E->R^2^2) s (e2:num->R) 1))
              (ring_mul A (e1 1) (matrix_action A rh s e2 0)))` THEN
    EXISTS_TAC
     `\s. ring_mul (A:R ring) di
            (ring_sub A
              (ring_mul A (matrix_action A (rh:E->R^2^2) s (e2:num->R) 0)
                          ((e2:num->R) 1))
              (ring_mul A (matrix_action A rh s e2 1) (e2 0)))` THEN
    X_GEN_TAC `s:E` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_ADD; K3_LOCAL_F4] THEN
        NO_TAC) THEN
    USE_THEN "linec" (X_CHOOSE_THEN `z:R` STRIP_ASSUME_TAC o
      C MATCH_MP (ASSUME `(s:E) IN group_carrier G`)) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "di1" MP_TAC THEN K3_RING_HYP_TAC[K3_LOCAL_F4];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`chi1:E->R`; `chi2:E->R`; `cc:E->R`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:E` THEN DISCH_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `s:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mat" (MP_TAC o SPEC `s:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5) THEN
    SUBGOAL_THEN
     `ring_mul A ((chi1:E->R) s) ((chi2:E->R) s) =
      ring_matrix_det A ((rh:E->R^2^2) s)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o MATCH_MP K3_LOCAL_F5) THEN
      MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`; `e1:num->R`]
        K3_LOCAL_F3) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`; `e2:num->R`]
        K3_LOCAL_F3) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "di1" MP_TAC THEN
      K3_RING_HYP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`A:R ring`; `(chi1:E->R) s`; `(chi2:E->R) s`]
      RING_UNIT_MUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[K3_LOCAL_F1; K3_LOCAL_F2; K3_LOCAL_F4];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:E`; `t:E`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G s t IN group_carrier (G:E group)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "co" (MP_TAC o SPEC `group_mul G s t:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "co" (MP_TAC o SPEC `t:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "co" (MP_TAC o SPEC `s:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "mat" (MP_TAC o SPEC `s:E`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5) THEN
    MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`; `e1:num->R`]
      K3_LOCAL_F3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(q ==> a) /\ (q ==> b /\ c) ==> q ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`;
                     `matrix_action A (rh:E->R^2^2) t (e1:num->R)`]
        K3_LOCAL_F3) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[K3_LOCAL_F4; RING_MUL; RING_ADD]; ALL_TAC] THEN
      USE_THEN "act" (MP_TAC o SPECL [`s:E`; `t:E`; `e1:num->R`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "di1" MP_TAC THEN
      K3_RING_HYP_TAC[];
      MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`; `e2:num->R`]
        K3_LOCAL_F3) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`A:R ring`; `rh:E->R^2^2`; `s:E`;
                     `matrix_action A (rh:E->R^2^2) t (e2:num->R)`]
        K3_LOCAL_F3) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[K3_LOCAL_F4; RING_MUL; RING_ADD]; ALL_TAC] THEN
      USE_THEN "act" (MP_TAC o SPECL [`s:E`; `t:E`; `e2:num->R`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "di1" MP_TAC THEN
      REWRITE_TAC[IMP_IMP] THEN
      MATCH_MP_TAC(TAUT `(p ==> a) /\ (p ==> b) ==> p ==> a /\ b`) THEN
      CONJ_TAC THEN K3_RING_HYP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:E`; `z:R`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `e2:num->R`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> MP_TAC(AP_THM th `1`) THEN MP_TAC(AP_THM th `0`)))) THEN
  REWRITE_TAC[K3_LOCAL_F2] THEN
  USE_THEN "co" (MP_TAC o SPEC `s:E`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "di1" MP_TAC THEN K3_RING_HYP_TAC[]);;

(* The matrix form of the frame: for a group homomorphism X from G to        *)
(* general_linear_group A and an invertible P whose first column spans an    *)
(* X-stable line, Y t = P^-1 X(t) P has Y21 = 0, unit diagonal entries with  *)
(* Y11 Y22 = det X(t), a multiplicative diagonal and a cocycle corner, and   *)
(* Y22 = z when X t - z maps into the line.                                  *)

let RING_MATRIX_CONJUGATE_LINE_FRAME_2 = prove
 (`!(G:E group) (A:R ring) (X:E->R^2^2) (P:R^2^2) (Y:E->R^2^2).
        group_homomorphism (G,general_linear_group A) X /\
        ring_matrix A P /\ ring_unit A (ring_matrix_det A P) /\
        (!t. Y t = ring_matrix_mul A (ring_matrix_inv A P)
                     (ring_matrix_mul A (X t) P)) /\
        (!t. t IN group_carrier G
             ==> ring_matrix_vector_mul A (X t) (lambda i. P$i$1) IN
                 ring_vector_line A (lambda i. P$i$1))
        ==> (!t. t IN group_carrier G
                 ==> ring_matrix A (Y t) /\
                     (Y t)$1$1 IN ring_carrier A /\
                     (Y t)$1$2 IN ring_carrier A /\
                     (Y t)$2$2 IN ring_carrier A /\
                     (Y t)$2$1 = ring_0 A /\
                     ring_mul A ((Y t)$1$1) ((Y t)$2$2) =
                     ring_matrix_det A (X t) /\
                     ring_unit A ((Y t)$1$1) /\ ring_unit A ((Y t)$2$2)) /\
            (!s t. s IN group_carrier G /\ t IN group_carrier G
                   ==> (Y(group_mul G s t))$1$1 =
                       ring_mul A ((Y s)$1$1) ((Y t)$1$1) /\
                       (Y(group_mul G s t))$2$2 =
                       ring_mul A ((Y s)$2$2) ((Y t)$2$2) /\
                       (Y(group_mul G s t))$1$2 =
                       ring_add A (ring_mul A ((Y s)$1$1) ((Y t)$1$2))
                                  (ring_mul A ((Y s)$1$2) ((Y t)$2$2))) /\
            (!t z. t IN group_carrier G /\ z IN ring_carrier A /\
                   (!x. ring_vector A x
                        ==> ((lambda i. ring_sub A
                                (ring_matrix_vector_mul A (X t) x$i)
                                (ring_mul A z (x$i))):R^2) IN
                            ring_vector_line A (lambda i. P$i$1))
                   ==> (Y t)$2$2 = z) /\
            (!t. t IN group_carrier G /\
                 (!x. ring_vector A x
                      ==> ((lambda i. ring_sub A
                              (ring_matrix_vector_mul A (X t) x$i)
                              (x$i)):R^2) IN
                          ring_vector_line A (lambda i. P$i$1))
                 ==> (Y t)$2$2 = ring_1 A)`,
  let K3_RING_HYP_TAC thl =
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC thl)) in
  let K3_LOCAL_F5 = prove
   (`!(A:R ring) (m:R^2^2).
          ring_matrix A m
          ==> (m$1$1 IN ring_carrier A /\ m$1$2 IN ring_carrier A /\
               m$2$1 IN ring_carrier A /\ m$2$2 IN ring_carrier A) /\
              ring_matrix_det A m =
              ring_sub A (ring_mul A (m$1$1) (m$2$2))
                         (ring_mul A (m$1$2) (m$2$1))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_MAT2_EXPAND]) THEN
    REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]) in
  let K3_LOCAL_COL2 = prove
   (`!(E:A ring) (P:A^2^2) (R:A^2^2) x1 x2.
          ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
          ring_matrix E R /\ x1 IN ring_carrier E /\ x2 IN ring_carrier E
          ==> ring_add E (ring_mul E (R$1$1) (P$1$2))
                         (ring_mul E (R$1$2) (P$2$2)) =
              ring_add E (ring_mul E x1 (P$1$1)) (ring_mul E x2 (P$1$2)) /\
              ring_add E (ring_mul E (R$2$1) (P$1$2))
                         (ring_mul E (R$2$2) (P$2$2)) =
              ring_add E (ring_mul E x1 (P$2$1)) (ring_mul E x2 (P$2$2))
              ==> x1 = (ring_matrix_mul E (ring_matrix_inv E P)
                          (ring_matrix_mul E R P))$1$2 /\
                  x2 = (ring_matrix_mul E (ring_matrix_inv E P)
                          (ring_matrix_mul E R P))$2$2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (P:A^2^2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (R:A^2^2)`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `ring_unit (E:A ring) (ring_matrix_det E (P:A^2^2))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:A^2^2) = ring_mat2 (P$1$1) (P$1$2) (P$2$1) (P$2$2)`
    SUBST1_TAC THENL [MATCH_ACCEPT_TAC RING_MAT2_EXPAND; ALL_TAC] THEN
    SUBGOAL_THEN
     `(R:A^2^2) = ring_mat2 (R$1$1) (R$1$2) (R$2$1) (R$2$2)`
    SUBST1_TAC THENL [MATCH_ACCEPT_TAC RING_MAT2_EXPAND; ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2] THEN
    ABBREV_TAC
     `di = ring_inv (E:A ring)
            (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                        (ring_mul E (P$1$2) (P$2$1)))` THEN
    SUBGOAL_THEN
     `(di:A) IN ring_carrier E /\
      ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "di" THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_SUB; RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD; RING_NEG] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    UNDISCH_TAC
     `ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E` THEN
    MATCH_MP_TAC(TAUT
     `(d ==> a ==> b) /\ (d ==> a ==> c) ==> d ==> a ==> b /\ c`) THEN
    CONJ_TAC THEN K3_RING_HYP_TAC[]) in
  let K3_LOCAL_COL1 = prove
   (`!(E:A ring) (P:A^2^2) (R:A^2^2) x1 x2.
          ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
          ring_matrix E R /\ x1 IN ring_carrier E /\ x2 IN ring_carrier E
          ==> ring_add E (ring_mul E (R$1$1) (P$1$1))
                         (ring_mul E (R$1$2) (P$2$1)) =
              ring_add E (ring_mul E x1 (P$1$1)) (ring_mul E x2 (P$1$2)) /\
              ring_add E (ring_mul E (R$2$1) (P$1$1))
                         (ring_mul E (R$2$2) (P$2$1)) =
              ring_add E (ring_mul E x1 (P$2$1)) (ring_mul E x2 (P$2$2))
              ==> x1 = (ring_matrix_mul E (ring_matrix_inv E P)
                          (ring_matrix_mul E R P))$1$1 /\
                  x2 = (ring_matrix_mul E (ring_matrix_inv E P)
                          (ring_matrix_mul E R P))$2$1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (P:A^2^2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (R:A^2^2)`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `ring_unit (E:A ring) (ring_matrix_det E (P:A^2^2))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:A^2^2) = ring_mat2 (P$1$1) (P$1$2) (P$2$1) (P$2$2)`
    SUBST1_TAC THENL [MATCH_ACCEPT_TAC RING_MAT2_EXPAND; ALL_TAC] THEN
    SUBGOAL_THEN
     `(R:A^2^2) = ring_mat2 (R$1$1) (R$1$2) (R$2$1) (R$2$2)`
    SUBST1_TAC THENL [MATCH_ACCEPT_TAC RING_MAT2_EXPAND; ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2] THEN
    ABBREV_TAC
     `di = ring_inv (E:A ring)
            (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                        (ring_mul E (P$1$2) (P$2$1)))` THEN
    SUBGOAL_THEN
     `(di:A) IN ring_carrier E /\
      ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "di" THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_SUB; RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD; RING_NEG] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    UNDISCH_TAC
     `ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E` THEN
    MATCH_MP_TAC(TAUT
     `(d ==> a ==> b) /\ (d ==> a ==> c) ==> d ==> a ==> b /\ c`) THEN
    CONJ_TAC THEN K3_RING_HYP_TAC[]) in
  let K3_LOCAL_CONJ = prove
   (`!(A:R ring) (P:R^N^N) (M1:R^N^N) M2.
          ring_matrix A P /\ ring_unit A (ring_matrix_det A P) /\
          ring_matrix A M1 /\ ring_matrix A M2
          ==> ring_matrix_mul A (ring_matrix_inv A P)
                (ring_matrix_mul A (ring_matrix_mul A M1 M2) P) =
              ring_matrix_mul A
                (ring_matrix_mul A (ring_matrix_inv A P)
                   (ring_matrix_mul A M1 P))
                (ring_matrix_mul A (ring_matrix_inv A P)
                   (ring_matrix_mul A M2 P)) /\
              ring_matrix_det A (ring_matrix_mul A (ring_matrix_inv A P)
                                   (ring_matrix_mul A M1 P)) =
              ring_matrix_det A M1`,
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV] THEN
      SUBGOAL_THEN
       `ring_matrix_mul A
          (ring_matrix_mul A (ring_matrix_mul A (ring_matrix_inv A P) M1) P)
          (ring_matrix_inv A P) =
        ring_matrix_mul A (ring_matrix_inv A (P:R^N^N)) (M1:R^N^N)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL;
                     RING_MATRIX_INV; RING_MATRIX_MUL_RINV;
                     RING_MATRIX_MUL_RID];
        REFL_TAC];
      SUBGOAL_THEN
       `ring_mul A (ring_matrix_det A (ring_matrix_inv A (P:R^N^N)))
                   (ring_matrix_det A P) = ring_1 A`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; RING_MATRIX_INV;
                     RING_MATRIX_MUL_LINV; RING_MATRIX_DET_1];
        ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV]]
          THEN
      MP_TAC(ISPECL [`A:R ring`; `ring_matrix_inv A (P:R^N^N)`]
        RING_MATRIX_DET) THEN
      MP_TAC(ISPECL [`A:R ring`; `P:R^N^N`] RING_MATRIX_DET) THEN
      MP_TAC(ISPECL [`A:R ring`; `M1:R^N^N`] RING_MATRIX_DET) THEN
      CONV_TAC RING_RULE]) in
  let K3_LOCAL_MV2 = prove
   (`!(A:R ring) (M:R^2^2) (v:R^2).
          ring_matrix A M /\ v$1 IN ring_carrier A /\ v$2 IN ring_carrier A
          ==> (ring_matrix_vector_mul A M v)$1 =
              ring_add A (ring_mul A (M$1$1) (v$1))
                (ring_mul A (M$1$2) (v$2)) /\
              (ring_matrix_vector_mul A M v)$2 =
              ring_add A (ring_mul A (M$2$1) (v$1)) (ring_mul A (M$2$2) (v$2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5) THEN
    SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL]) in
  let K3_LOCAL_TRI2 = prove
   (`!(A:R ring) (U:R^2^2) (V:R^2^2).
          ring_matrix A U /\ ring_matrix A V /\
          U$2$1 = ring_0 A /\ V$2$1 = ring_0 A
          ==> (ring_matrix_mul A U V)$1$1 = ring_mul A (U$1$1) (V$1$1) /\
              (ring_matrix_mul A U V)$2$2 = ring_mul A (U$2$2) (V$2$2) /\
              (ring_matrix_mul A U V)$1$2 =
              ring_add A (ring_mul A (U$1$1) (V$1$2))
                         (ring_mul A (U$1$2) (V$2$2)) /\
              (ring_matrix_mul A U V)$2$1 = ring_0 A`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (A:R ring) (U:R^2^2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (A:R ring) (V:R^2^2)`)) THEN
    SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_0] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL; RING_0]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5 o
    check (fun th -> concl th = `ring_matrix (A:R ring) (P:R^2^2)`)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                         "group_homomorphism" with _ -> false)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gl") (LABEL_TAC "hom")) THEN
  SUBGOAL_THEN
   `ring_vector A ((lambda i. (P:R^2^2)$i$1):R^2) /\
    ring_vector A ((lambda i. (P:R^2^2)$i$2):R^2) /\
    ((lambda i. (P:R^2^2)$i$1):R^2)$1 = P$1$1 /\
    ((lambda i. (P:R^2^2)$i$1):R^2)$2 = P$2$1 /\
    ((lambda i. (P:R^2^2)$i$2):R^2)$1 = P$1$2 /\
    ((lambda i. (P:R^2^2)$i$2):R^2)$2 = P$2$2`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[FORALL_2; LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  (* the basic facts at one t *)
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> ring_matrix A ((Y:E->R^2^2) t) /\ (Y t)$2$1 = ring_0 A /\
            ring_matrix_det A (Y t) = ring_matrix_det A ((X:E->R^2^2) t)`
  (LABEL_TAC "basic") THENL
   [X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    USE_THEN "gl" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(t:E) IN group_carrier G`))) THEN
        ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[K3_LOCAL_CONJ]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:E` o check (fun th ->
      can (find_term (fun u -> try fst(dest_const u) = "ring_vector_line"
                               with _ -> false)) (concl th) &&
      not(can (find_term (fun u -> try fst(dest_const u) = "ring_vector"
                                   with _ -> false)) (concl th)))) THEN
    ASM_REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `\v:R^2. v$1` th) THEN
                         MP_TAC(AP_TERM `\v:R^2. v$2` th)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5 o
      check (fun th ->
        concl th = `ring_matrix (A:R ring) ((X:E->R^2^2) t)`)) THEN
    ASM_SIMP_TAC[K3_LOCAL_MV2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`A:R ring`; `P:R^2^2`; `(X:E->R^2^2) t`; `c:R`;
                   `ring_0 A:R`] K3_LOCAL_COL1) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL];
      MESON_TAC[]];
    ALL_TAC] THEN
  (* multiplicativity of Y *)
  SUBGOAL_THEN
   `!s t. s IN group_carrier G /\ t IN group_carrier G
          ==> (Y:E->R^2^2) (group_mul G s t) = ring_matrix_mul A (Y s) (Y t)`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (fun th -> ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    MP_TAC(ISPECL [`A:R ring`; `P:R^2^2`; `(X:E->R^2^2) s`;
                   `(X:E->R^2^2) t`] K3_LOCAL_CONJ) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* Y22 from a line clause, general z *)
  SUBGOAL_THEN
   `!t z. t IN group_carrier G /\ z IN ring_carrier A /\
          ((lambda i. ring_sub A
              ((ring_matrix_vector_mul A ((X:E->R^2^2) t)
                 (lambda i. (P:R^2^2)$i$2))$i)
              (ring_mul A z (((lambda i. P$i$2):R^2)$i))):R^2) IN
          ring_vector_line A (lambda i. P$i$1)
          ==> ((Y:E->R^2^2) t)$2$2 = z`
  (LABEL_TAC "y22") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "gl" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(t:E) IN group_carrier G`))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5 o
      check (fun th ->
        concl th = `ring_matrix (A:R ring) ((X:E->R^2^2) t)`)) THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `\v:R^2. v$1` th) THEN
                         MP_TAC(AP_TERM `\v:R^2. v$2` th)) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; K3_LOCAL_MV2] THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`A:R ring`; `P:R^2^2`; `(X:E->R^2^2) t`; `c:R`;
                   `z:R`] K3_LOCAL_COL2) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `ring_sub (A:R ring)`)) (concl th)))) THEN
      K3_RING_HYP_TAC[RING_ADD; RING_MUL];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(strip_forall(concl th)) in
     is_eq b && (try fst(dest_var(rator(lhs b))) = "Y" with _ -> false)))) THEN
  REPEAT CONJ_TAC THENL
   [(* basic facts *)
    X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    USE_THEN "basic" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(t:E) IN group_carrier G`))) THEN
    USE_THEN "gl" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(t:E) IN group_carrier G`))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th ->
        concl th = `ring_matrix (A:R ring) ((Y:E->R^2^2) t)`)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul A (((Y:E->R^2^2) t)$1$1) ((Y t)$2$2) =
      ring_matrix_det A ((X:E->R^2^2) t)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        rand(concl th) = `ring_matrix_det A ((X:E->R^2^2) t)` &&
        lhand(concl th) = `ring_matrix_det A ((Y:E->R^2^2) t)`
        then SUBST1_TAC(SYM th) else failwith "no") THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`A:R ring`; `((Y:E->R^2^2) t)$1$1`;
                   `((Y:E->R^2^2) t)$2$2`] RING_UNIT_MUL_EQ) THEN
    ASM_SIMP_TAC[];
    (* multiplicativity *)
    MAP_EVERY X_GEN_TAC [`s:E`; `t:E`] THEN STRIP_TAC THEN
    USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`A:R ring`; `(Y:E->R^2^2) s`; `(Y:E->R^2^2) t`]
      K3_LOCAL_TRI2) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    (* general z *)
    REPEAT STRIP_TAC THEN USE_THEN "y22" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    (* z = 1 *)
    REPEAT STRIP_TAC THEN USE_THEN "y22" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(lambda i. (P:R^2^2)$i$2):R^2`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `!s x y:R^2. x = y ==> x IN s ==> y IN s`) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_LID]]);;

(* Over a local ring E, with B = dual_numbers_ring E and P a 2x2 matrix with *)
(* unit determinant and columns v1, v2: (i) a unimodular u in B^2 whose FST  *)
(* spans a stable line on which an element acts by z0 with z0 - 1 a unit is  *)
(* a unit multiple of (v1, s v2); (ii) in the frame e1 = (v1, s v2), e2 =    *)
(* (v2, 0) the corner and the diagonal of a B-matrix family are read off     *)
(* from P^-1 R P and P^-1 L P (R, L its FST and SND matrices).               *)

let DUAL_NUMBERS_LINE_FRAME_2 = prove
 (`(!(E:A ring) (P:A^2^2) (u:num->A#A) z c.
      ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
      u IN group_carrier(FST(free_module (dual_numbers_ring E)
                                         {i:num | i < 2})) /\
      z IN ring_carrier E /\ c IN ring_carrier E /\
      ring_unit E (ring_sub E z (ring_1 E)) /\
      (!i. i < 2
           ==> ring_mul E z (P$(i+1)$1) =
               ring_add E (P$(i+1)$1) (ring_mul E c (FST(u i))))
      ==> ?w s e1 e2.
            ring_unit (dual_numbers_ring E) w /\ s IN ring_carrier E /\
            e1 = SND(free_module (dual_numbers_ring E) {i:num | i < 2}) w u /\
            e1 IN group_carrier(FST(free_module (dual_numbers_ring E)
                                                {i:num | i < 2})) /\
            e2 IN group_carrier(FST(free_module (dual_numbers_ring E)
                                                {i:num | i < 2})) /\
            (!i. i < 2
                 ==> e1 i = (P$(i+1)$1,ring_mul E s (P$(i+1)$2)) /\
                     e2 i = (P$(i+1)$2,ring_0 E)) /\
            ring_unit (dual_numbers_ring E)
              (ring_sub (dual_numbers_ring E)
                 (ring_mul (dual_numbers_ring E) (e1 0) (e2 1))
                 (ring_mul (dual_numbers_ring E) (e1 1) (e2 0)))) /\
   (!(E:A ring) (P:A^2^2) s (e1:num->A#A) e2 (rr:H->(A#A)^2^2) g cc c2.
      ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
      s IN ring_carrier E /\
      (!i. i < 2
           ==> e1 i = (P$(i+1)$1,ring_mul E s (P$(i+1)$2)) /\
               e2 i = (P$(i+1)$2,ring_0 E)) /\
      ring_matrix (dual_numbers_ring E) (rr g) /\
      cc IN ring_carrier(dual_numbers_ring E) /\
      c2 IN ring_carrier(dual_numbers_ring E) /\
      matrix_action (dual_numbers_ring E) rr g e2 =
      group_mul (FST(free_module (dual_numbers_ring E) {i:num | i < 2}))
        (SND(free_module (dual_numbers_ring E) {i:num | i < 2}) cc e1)
        (SND(free_module (dual_numbers_ring E) {i:num | i < 2}) c2 e2)
      ==> FST cc =
          (ring_matrix_mul E (ring_matrix_inv E P)
             (ring_matrix_mul E (ring_matrix_map FST (rr g)) P))$1$2 /\
          FST c2 =
          (ring_matrix_mul E (ring_matrix_inv E P)
             (ring_matrix_mul E (ring_matrix_map FST (rr g)) P))$2$2 /\
          SND cc =
          (ring_matrix_mul E (ring_matrix_inv E P)
             (ring_matrix_mul E (ring_matrix_map SND (rr g)) P))$1$2)`,
  let K3_RING_HYP_TAC thl =
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC thl)) in
  let K3_LOCAL_F0 = prove
   (`!(A:R ring) (v:num->R).
          v IN group_carrier(FST(free_module A {j:num | j < 2}))
          ==> v 0 IN ring_carrier A /\ v 1 IN ring_carrier A`,
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[ARITH]) in
  let K3_LOCAL_F2 = prove
   (`!(A:R ring) z (u:num->R) v.
          EXTENSIONAL {j:num | j < 2}
            (SND(free_module A {j:num | j < 2}) z v) /\
          EXTENSIONAL {j:num | j < 2}
            (group_mul (FST(free_module A {j:num | j < 2})) u v) /\
          SND(free_module A {j:num | j < 2}) z v 0 = ring_mul A z (v 0) /\
          SND(free_module A {j:num | j < 2}) z v 1 = ring_mul A z (v 1) /\
          group_mul (FST(free_module A {j:num | j < 2})) u v 0 =
          ring_add A (u 0) (v 0) /\
          group_mul (FST(free_module A {j:num | j < 2})) u v 1 =
          ring_add A (u 1) (v 1)`,
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH]) in
  let K3_LOCAL_F5 = prove
   (`!(A:R ring) (m:R^2^2).
          ring_matrix A m
          ==> (m$1$1 IN ring_carrier A /\ m$1$2 IN ring_carrier A /\
               m$2$1 IN ring_carrier A /\ m$2$2 IN ring_carrier A) /\
              ring_matrix_det A m =
              ring_sub A (ring_mul A (m$1$1) (m$2$2))
                         (ring_mul A (m$1$2) (m$2$1))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_MAT2_EXPAND]) THEN
    REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]) in
  let K3_LOCAL_F3 = prove
   (`!(A:R ring) (rh:E->R^2^2) s (v:num->R).
          ring_matrix A (rh s) /\
          v 0 IN ring_carrier A /\ v 1 IN ring_carrier A
          ==> matrix_action A rh s v 0 =
              ring_add A (ring_mul A ((rh s)$1$1) (v 0))
                         (ring_mul A ((rh s)$1$2) (v 1)) /\
              matrix_action A rh s v 1 =
              ring_add A (ring_mul A ((rh s)$2$1) (v 0))
                         (ring_mul A ((rh s)$2$2) (v 1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o MATCH_MP K3_LOCAL_F5) THEN
    SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH]) in
  let K3_LOCAL_DN_OPS = prove
   (`!(E:A ring) x y.
          FST(ring_add (dual_numbers_ring E) x y) = ring_add E (FST x)
            (FST y) /\
          SND(ring_add (dual_numbers_ring E) x y) = ring_add E (SND x)
            (SND y) /\
          FST(ring_mul (dual_numbers_ring E) x y) = ring_mul E (FST x)
            (FST y) /\
          SND(ring_mul (dual_numbers_ring E) x y) =
          ring_add E (ring_mul E (FST x) (SND y)) (ring_mul E (FST y) (SND x))`,
    REWRITE_TAC[FORALL_PAIR_THM; DUAL_NUMBERS_RING; FST; SND]) in
  let K3_LOCAL_DN_CARRIER = prove
   (`!(E:A ring) x.
          x IN ring_carrier(dual_numbers_ring E) <=>
          FST x IN ring_carrier E /\ SND x IN ring_carrier E`,
    REWRITE_TAC[FORALL_PAIR_THM; DUAL_NUMBERS_RING; IN_CROSS; FST; SND]) in
  let K3_LOCAL_COL2 = prove
   (`!(E:A ring) (P:A^2^2) (R:A^2^2) x1 x2.
          ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
          ring_matrix E R /\ x1 IN ring_carrier E /\ x2 IN ring_carrier E
          ==> ring_add E (ring_mul E (R$1$1) (P$1$2))
                         (ring_mul E (R$1$2) (P$2$2)) =
              ring_add E (ring_mul E x1 (P$1$1)) (ring_mul E x2 (P$1$2)) /\
              ring_add E (ring_mul E (R$2$1) (P$1$2))
                         (ring_mul E (R$2$2) (P$2$2)) =
              ring_add E (ring_mul E x1 (P$2$1)) (ring_mul E x2 (P$2$2))
              ==> x1 = (ring_matrix_mul E (ring_matrix_inv E P)
                          (ring_matrix_mul E R P))$1$2 /\
                  x2 = (ring_matrix_mul E (ring_matrix_inv E P)
                          (ring_matrix_mul E R P))$2$2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (P:A^2^2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (R:A^2^2)`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `ring_unit (E:A ring) (ring_matrix_det E (P:A^2^2))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(P:A^2^2) = ring_mat2 (P$1$1) (P$1$2) (P$2$1) (P$2$2)`
    SUBST1_TAC THENL [MATCH_ACCEPT_TAC RING_MAT2_EXPAND; ALL_TAC] THEN
    SUBGOAL_THEN
     `(R:A^2^2) = ring_mat2 (R$1$1) (R$1$2) (R$2$1) (R$2$2)`
    SUBST1_TAC THENL [MATCH_ACCEPT_TAC RING_MAT2_EXPAND; ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_MAT2] THEN
    ABBREV_TAC
     `di = ring_inv (E:A ring)
            (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                        (ring_mul E (P$1$2) (P$2$1)))` THEN
    SUBGOAL_THEN
     `(di:A) IN ring_carrier E /\
      ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "di" THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_SUB; RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_ADD; RING_NEG] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    UNDISCH_TAC
     `ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E` THEN
    MATCH_MP_TAC(TAUT
     `(d ==> a ==> b) /\ (d ==> a ==> c) ==> d ==> a ==> b /\ c`) THEN
    CONJ_TAC THEN K3_RING_HYP_TAC[]) in
  let K3_LOCAL_DUAL_COORDS = prove
   (`!(E:A ring) (P:A^2^2) s (e1:num->A#A) e2 (rr:H->(A#A)^2^2) g cc c2.
        ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
        s IN ring_carrier E /\
        (!i. i < 2
             ==> e1 i = (P$(i+1)$1,ring_mul E s (P$(i+1)$2)) /\
                 e2 i = (P$(i+1)$2,ring_0 E)) /\
        ring_matrix (dual_numbers_ring E) (rr g) /\
        cc IN ring_carrier(dual_numbers_ring E) /\
        c2 IN ring_carrier(dual_numbers_ring E) /\
        matrix_action (dual_numbers_ring E) rr g e2 =
        group_mul (FST(free_module (dual_numbers_ring E) {i:num | i < 2}))
          (SND(free_module (dual_numbers_ring E) {i:num | i < 2}) cc e1)
          (SND(free_module (dual_numbers_ring E) {i:num | i < 2}) c2 e2)
        ==> FST cc =
            (ring_matrix_mul E (ring_matrix_inv E P)
               (ring_matrix_mul E (ring_matrix_map FST (rr g)) P))$1$2 /\
            FST c2 =
            (ring_matrix_mul E (ring_matrix_inv E P)
               (ring_matrix_mul E (ring_matrix_map FST (rr g)) P))$2$2 /\
            SND cc =
            (ring_matrix_mul E (ring_matrix_inv E P)
               (ring_matrix_mul E (ring_matrix_map SND (rr g)) P))$1$2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) then MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)
      else failwith "not the component clause") THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (P:A^2^2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[K3_LOCAL_DN_CARRIER] o
      CONJUNCT1 o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th =
        `ring_matrix (dual_numbers_ring(E:A ring)) ((rr:H->(A#A)^2^2) g)`)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[K3_LOCAL_DN_CARRIER] o
      check (fun th -> concl th =
        `(cc:A#A) IN ring_carrier(dual_numbers_ring(E:A ring))`)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[K3_LOCAL_DN_CARRIER] o
      check (fun th -> concl th =
        `(c2:A#A) IN ring_carrier(dual_numbers_ring(E:A ring))`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "matrix_action"
       with _ -> false))) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_THM th `1`) THEN MP_TAC(AP_THM th `0`)) THEN
    MP_TAC(ISPECL [`dual_numbers_ring(E:A ring)`; `rr:H->(A#A)^2^2`; `g:H`;
                   `e2:num->A#A`] K3_LOCAL_F3) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[K3_LOCAL_DN_CARRIER; FST; SND] THEN ASM_SIMP_TAC[RING_0];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[K3_LOCAL_F2] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "f0" (REWRITE_RULE[K3_LOCAL_DN_OPS; FST; SND]
                       (AP_TERM `FST:A#A->A` th)) THEN
      LABEL_TAC "s0" (REWRITE_RULE[K3_LOCAL_DN_OPS; FST; SND]
                       (AP_TERM `SND:A#A->A` th))) THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "f1" (REWRITE_RULE[K3_LOCAL_DN_OPS; FST; SND]
                       (AP_TERM `FST:A#A->A` th)) THEN
      LABEL_TAC "s1" (REWRITE_RULE[K3_LOCAL_DN_OPS; FST; SND]
                       (AP_TERM `SND:A#A->A` th))) THEN
    SUBGOAL_THEN
     `ring_matrix (E:A ring) (ring_matrix_map FST ((rr:H->(A#A)^2^2) g)) /\
      ring_matrix E (ring_matrix_map SND (rr g))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`E:A ring`; `P:A^2^2`;
                   `ring_matrix_map FST ((rr:H->(A#A)^2^2) g)`;
                   `FST(cc:A#A)`; `FST(c2:A#A)`] K3_LOCAL_COL2) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`E:A ring`; `P:A^2^2`;
                   `ring_matrix_map SND ((rr:H->(A#A)^2^2) g)`;
                   `SND(cc:A#A)`;
                   `ring_add (E:A ring) (ring_mul E (FST(cc:A#A)) s)
                      (SND(c2:A#A))`] K3_LOCAL_COL2) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "s0" MP_TAC THEN K3_RING_HYP_TAC[];
        USE_THEN "s1" MP_TAC THEN K3_RING_HYP_TAC[]];
      SIMP_TAC[]]) in
  let K3_LOCAL_DN_UNIT = prove
   (`!(E:A ring) x y.
          x IN ring_carrier E /\ y IN ring_carrier E /\ ring_unit E x
          ==> ring_unit (dual_numbers_ring E) (x,y)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv E x:A IN ring_carrier E /\ ring_mul E x (ring_inv E x) =
      ring_1 E`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv E x:A`,`xi:A`) THEN GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ring_unit; DUAL_NUMBERS_RING; IN_CROSS] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(xi,ring_neg E (ring_mul E y (ring_mul E xi xi))):A#A` THEN
    ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_NEG; RING_MUL; PAIR_EQ] THEN
    UNDISCH_TAC `ring_mul E x xi:A = ring_1 E` THEN K3_RING_HYP_TAC[]) in
  let K3_LOCAL_PAIR_EQ = prove
   (`!p q:A#B. p = q <=> FST p = FST q /\ SND p = SND q`,
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]) in
  let K3_LOCAL_DN_NEG = prove
   (`!(E:A ring) x y.
          x IN ring_carrier E /\ y IN ring_carrier E
          ==> ring_neg (dual_numbers_ring E) (x,y) =
              (ring_neg E x,ring_neg E y)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`dual_numbers_ring(E:A ring)`; `(x,y):A#A`;
                   `(ring_neg E x,ring_neg E y):A#A`] RING_ADD_EQ_0) THEN
    ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_NEG; RING_ADD_RNEG]) in
  let K3_LOCAL_DN_SUB = prove
   (`!(E:A ring) x y x' y'.
          x IN ring_carrier E /\ y IN ring_carrier E /\
          x' IN ring_carrier E /\ y' IN ring_carrier E
          ==> ring_sub (dual_numbers_ring E) (x,y) (x',y') =
              (ring_sub E x x',ring_sub E y y')`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[K3_LOCAL_DN_NEG; DUAL_NUMBERS_RING]) in
  let K3_CARRIER_TAC =
    REPEAT(FIRST[FIRST_ASSUM ACCEPT_TAC; CONJ_TAC; MATCH_MP_TAC RING_MUL;
                 MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_ADD;
                 MATCH_MP_TAC RING_NEG; MATCH_ACCEPT_TAC RING_0;
                 MATCH_ACCEPT_TAC RING_1]) in
  let K3_LOCAL_DN_DET = prove
   (`!(E:A ring) a b c d s.
          a IN ring_carrier E /\ b IN ring_carrier E /\
          c IN ring_carrier E /\ d IN ring_carrier E /\ s IN ring_carrier E /\
          ring_unit E (ring_sub E (ring_mul E a d) (ring_mul E b c))
          ==> ring_unit (dual_numbers_ring E)
                (ring_sub (dual_numbers_ring E)
                   (ring_mul (dual_numbers_ring E) (a,ring_mul E s b)
                                                   (d,ring_0 E))
                   (ring_mul (dual_numbers_ring E) (c,ring_mul E s d)
                                                   (b,ring_0 E)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul E s b:A IN ring_carrier E /\ ring_mul E s d IN ring_carrier E`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    REWRITE_TAC[DUAL_NUMBERS_RING] THEN
    ASM_SIMP_TAC[K3_LOCAL_DN_SUB; RING_MUL; RING_ADD; RING_0] THEN
    MATCH_MP_TAC K3_LOCAL_DN_UNIT THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_ADD; RING_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "ring_unit"
      with _ -> false)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN K3_RING_HYP_TAC[]) in
  let K3_LOCAL_DUAL_FRAME_I = prove
   (`!(E:A ring) (P:A^2^2) (u:num->A#A) z c.
        ring_matrix E P /\ ring_unit E (ring_matrix_det E P) /\
        u IN group_carrier(FST(free_module (dual_numbers_ring E)
                                           {i:num | i < 2})) /\
        z IN ring_carrier E /\ c IN ring_carrier E /\
        ring_unit E (ring_sub E z (ring_1 E)) /\
        (!i. i < 2
             ==> ring_mul E z (P$(i+1)$1) =
                 ring_add E (P$(i+1)$1) (ring_mul E c (FST(u i))))
        ==> ?w s e1 e2.
              ring_unit (dual_numbers_ring E) w /\ s IN ring_carrier E /\
              e1 = SND(free_module (dual_numbers_ring E) {i:num | i < 2}) w u /\
              e1 IN group_carrier(FST(free_module (dual_numbers_ring E)
                                                  {i:num | i < 2})) /\
              e2 IN group_carrier(FST(free_module (dual_numbers_ring E)
                                                  {i:num | i < 2})) /\
              (!i. i < 2
                   ==> e1 i = (P$(i+1)$1,ring_mul E s (P$(i+1)$2)) /\
                       e2 i = (P$(i+1)$2,ring_0 E)) /\
              ring_unit (dual_numbers_ring E)
                (ring_sub (dual_numbers_ring E)
                   (ring_mul (dual_numbers_ring E) (e1 0) (e2 1))
                   (ring_mul (dual_numbers_ring E) (e1 1) (e2 0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) then MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)
      else failwith "not the column clause") THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP K3_LOCAL_F5 o
      check (fun th -> concl th = `ring_matrix (E:A ring) (P:A^2^2)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[K3_LOCAL_DN_CARRIER] o
      MATCH_MP K3_LOCAL_F0) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `ring_unit (E:A ring) (ring_matrix_det E (P:A^2^2))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `zi = ring_inv (E:A ring) (ring_sub E z (ring_1 E))` THEN
    ABBREV_TAC
     `di = ring_inv (E:A ring)
            (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                        (ring_mul E (P$1$2) (P$2$1)))` THEN
    SUBGOAL_THEN
     `(zi:A) IN ring_carrier E /\
      ring_mul E zi (ring_sub E z (ring_1 E)) = ring_1 E /\
      (di:A) IN ring_carrier E /\
      ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                (ring_mul E (P$1$2) (P$2$1))) = ring_1 E`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["zi"; "di"] THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_SUB; RING_MUL; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:A^2^2)$1$1 = ring_mul E (ring_mul E zi c) (FST((u:num->A#A) 0)) /\
      P$2$1 = ring_mul E (ring_mul E zi c) (FST(u 1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_mul"
         with _ -> false) &&
        not(can (find_term ((=) `di:A`)) (concl th))))) THEN
      K3_RING_HYP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `r = ring_mul (E:A ring) zi c` THEN
    SUBGOAL_THEN `(r:A) IN ring_carrier E` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `al = ring_mul (E:A ring) di
            (ring_sub E (ring_mul E ((P:A^2^2)$2$2)
                           (ring_mul E r (SND((u:num->A#A) 0))))
                        (ring_mul E (P$1$2) (ring_mul E r (SND(u 1)))))` THEN
    ABBREV_TAC
     `be = ring_mul (E:A ring) di
            (ring_sub E (ring_mul E ((P:A^2^2)$1$1)
                           (ring_mul E r (SND((u:num->A#A) 1))))
                        (ring_mul E (P$2$1) (ring_mul E r (SND(u 0)))))` THEN
    SUBGOAL_THEN `(al:A) IN ring_carrier E /\ (be:A) IN ring_carrier E`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN K3_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (E:A ring) r` ASSUME_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC
       `ring_mul (E:A ring)
          (ring_sub E (ring_mul E (FST((u:num->A#A) 0)) ((P:A^2^2)$2$2))
                      (ring_mul E (P$1$2) (FST(u 1)))) di` THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
      UNDISCH_TAC
       `ring_mul E di (ring_sub E (ring_mul E ((P:A^2^2)$1$1) (P$2$2))
                                  (ring_mul E (P$1$2) (P$2$1))) = ring_1 E` THEN
      ASM_REWRITE_TAC[] THEN K3_RING_HYP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(r,ring_neg (E:A ring) (ring_mul E al r)):A#A`; `be:A`;
      `SND(free_module (dual_numbers_ring(E:A ring)) {i:num | i < 2})
         (r,ring_neg E (ring_mul E al r)) (u:num->A#A)`;
      `RESTRICTION {i:num | i < 2} (\i. (P:A^2^2)$(i+1)$2,ring_0(E:A ring))`]
        THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_unit (dual_numbers_ring(E:A ring))
        (r,ring_neg (E:A ring) (ring_mul E al r))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC K3_LOCAL_DN_UNIT THEN ASM_SIMP_TAC[RING_NEG; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < 2
          ==> SND(free_module (dual_numbers_ring(E:A ring)) {i:num | i < 2})
                (r,ring_neg E (ring_mul E al r)) (u:num->A#A) i =
              ((P:A^2^2)$(i+1)$1,ring_mul E be (P$(i+1)$2)) /\
              RESTRICTION {i:num | i < 2} (\i. P$(i+1)$2,ring_0 E) i =
              (P$(i+1)$2,ring_0 E)`
    (LABEL_TAC "comp") THENL
     [REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
      GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[FREE_MODULE; RESTRICTION; IN_ELIM_THM; FST; SND] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[K3_LOCAL_PAIR_EQ; K3_LOCAL_DN_OPS; FST; SND] THEN
      MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
      CONJ_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) = `:A` &&
        (try let f = fst(dest_const(fst(strip_comb(rhs(concl th))))) in
             f = "ring_mul" ||
             f = "ring_1" && can (find_term ((=) `di:A`)) (concl th)
         with _ -> false)))) THEN
      K3_RING_HYP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`dual_numbers_ring(E:A ring)`;
                     `FST(free_module (dual_numbers_ring(E:A ring))
                                      {i:num | i < 2})`;
                     `SND(free_module (dual_numbers_ring(E:A ring))
                                      {i:num | i < 2})`] MODULE_SMUL) THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[K3_LOCAL_DN_CARRIER; FST; SND; RING_NEG; RING_MUL];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
      GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[K3_LOCAL_DN_CARRIER; FST; SND; RING_0];
      USE_THEN "comp" ACCEPT_TAC;
      USE_THEN "comp" (MP_TAC o SPEC `0`) THEN
      USE_THEN "comp" (MP_TAC o SPEC `1`) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)) THEN
      MATCH_MP_TAC K3_LOCAL_DN_DET THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]) in
  CONJ_TAC THENL
   [MATCH_ACCEPT_TAC K3_LOCAL_DUAL_FRAME_I;
    MATCH_ACCEPT_TAC K3_LOCAL_DUAL_COORDS]);;
