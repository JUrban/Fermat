(* ========================================================================= *)
(* The count of the flat classes in the unipotent case of the flat tangent   *)
(* bound.                                                                    *)
(*                                                                           *)
(* The setting is the p-adic side: p an odd prime, c an algebraically closed *)
(* field, algebraic over Q_p along h, g a nonarchimedean absolute value of c *)
(* whose unit ball is the integral closure of Z_p, G = Gal(c/Q_p), z0 a root *)
(* of p of order p^2 - 1. The inertia group is the set of the t in G with    *)
(* g(t y - y) < 1 on the unit ball, the tame group the set of its elements   *)
(* that fix z0, and the tame field M the field of the elements fixed by the  *)
(* tame group: its integers are a discrete valuation ring with uniformizer   *)
(* z0. V = k^2 is a plane over a finite field k of characteristic p with a   *)
(* discrete action of G whose determinant is the cyclotomic character, and   *)
(* which is the module of points of a finite flat group scheme over Z_p with *)
(* local Cartier dual. Then the tame group acts trivially on V, and an       *)
(* inertia element sg with sg z0 = a z0 acts with trace a + a^p and          *)
(* determinant a^(p+1) (PADIC_UNIPOTENT_FLAT_INERTIA_TYPE).                  *)
(*                                                                           *)
(* For a continuous crossed homomorphism z of G in ad V = Hom(V,V) and a     *)
(* character chi of ad V, a Kummer element y of (z,chi) has its p-th power   *)
(* in M, and z has level l when all these p-th powers are units of level l   *)
(* of M times p-th powers of M. The cocycles of level l are a submodule      *)
(* Lz(l), decreasing in l, and the cocycles with a flat tangent lift lie in  *)
(* Lz(p^2 - 2) (PADIC_FLAT_TAME_KUMMER_COCYCLES). This file proves that      *)
(* Lz(p^2 - 2) has dimension at most dim(ad V) + 1                           *)
(* (PADIC_UNIPOTENT_KUMMER_COCYCLES_DIMENSION), so that its classes in the   *)
(* first cohomology have dimension at most h^0 + 1: the unipotent case of    *)
(* the flat tangent bound, with the determinant among its hypotheses         *)
(* (PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND_DET).                         *)
(*                                                                           *)
(* The proof goes down the chain of the Lz(l). When z has level l, prime to  *)
(* p and below p^2 + p, the p-th power of a suitable Kummer element of       *)
(* (z,chi) is 1 + u z0^l modulo higher terms, and the residue of u, the      *)
(* leading coefficient, depends only on (z,chi): a p-th power of M that is a *)
(* unit of level l is one of level l + 1 (PADIC_TAME_LEVEL_PTH_POWER_STEP).  *)
(* The leading coefficient is additive in chi and in z, a scalar of k moves  *)
(* from z into chi, the inertia element sg multiplies it by a^l and replaces *)
(* chi by its conjugate, a Frobenius fixing z0 raises it to the p-th power,  *)
(* and it vanishes for all chi exactly when z has level l + 1. By the        *)
(* determinant the conjugate of chi by s is chi composed with the linear map *)
(* T_s = det(s) Ad(s^-1) of ad V, and by the type of V the map T of sg is a  *)
(* root of (X - d)(X^2 - (t^2 - 2 d) X + d^2), t and d the trace and the     *)
(* determinant of sg on V. For a of order p^2 - 1 the number a^l is a root   *)
(* of this cubic modulo the maximal ideal only for l = p^2 + 1 among the     *)
(* levels p^2 - 2, .., p^2 + p - 1 prime to p: at the other levels the       *)
(* leading coefficients vanish and Lz(l) = Lz(l + 1)                         *)
(* (PADIC_UNIPOTENT_KUMMER_COCYCLES_STEP). The level p^2 is no piece: the    *)
(* residue field is perfect (PADIC_TAME_KUMMER_LEVEL_STEP_P). At the level   *)
(* p^2 + 1 the leading coefficients are additive maps on the characters that *)
(* kill the fixed points of sg; these are at most |k|^2, the maps are        *)
(* eigenvectors of T for the residue of a^2 and are twisted by the           *)
(* Frobenius, so there are at most |k| of them, and two cocycles of level    *)
(* p^2 + 1 have a nontrivial combination of level p^2 + 2                    *)
(* (PADIC_UNIPOTENT_KUMMER_COCYCLES_CRITICAL). At the top, a unit of level   *)
(* p^2 + p of M is a p-th power, so a cocycle of that level vanishes on the  *)
(* tame group (PADIC_TAME_KUMMER_COCYCLES_TOP), and the cocycles that vanish *)
(* on the tame group have dimension at most dim(ad V): for an inertia        *)
(* element sg whose tame character has order e and an element f that         *)
(* generates the Galois group together with the inertia group, the linear    *)
(* map that sends z to e z(sg) + the sum of the sg^j z(f), j < e, is         *)
(* injective (PADIC_TAME_TRIVIAL_COCYCLES_DIMENSION).                        *)
(* ========================================================================= *)
(* Pruned for this repository: 114 of 118 theorems of this file are kept.    *)

let flat_unipotent_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/flat_unipotent_kummer.ml";;
type_invention_error := false;;
needs "FLT/flat_unipotent_type.ml";;
type_invention_error := false;;
needs "FLT/frobenius_twisted_eigen.ml";;
type_invention_error := false;;
needs "FLT/moduletracedet.ml";;
type_invention_error := true;;

let flat_unipotent_count_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The inertia group, the tame group (the inertia elements that fix z0) and  *)
(* the elements fixed by the tame group (the tame field), and the hypotheses *)
(* of the setting as one predicate: z0 is a root of p of an order e prime to *)
(* p. The theorems of the tame field and of the Kummer elements are restated *)
(* in these terms.                                                           *)
(* ------------------------------------------------------------------------- *)

let padic_inertia_group = new_definition
 `padic_inertia_group
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) =
        {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             !y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (t y) y) < &1}`;;

let padic_tame_group = new_definition
 `padic_tame_group
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) =
        {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0}`;;

let padic_tame_fixed = new_definition
 `padic_tame_fixed
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) (x:C) <=>
        !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (t y) y) < &1) /\
            t z0 = z0
            ==> t x = x`;;

let padic_tame_context = new_definition
 `padic_tame_context
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (e:num) (z0:C) <=>
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p`;;

let IN_PADIC_INERTIA_GROUP = prove
 (`!p (c:C ring) h g t.
        t IN padic_inertia_group (p,c,h,g) <=>
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1)`,
  REWRITE_TAC[padic_inertia_group; IN_ELIM_THM]);;

let IN_PADIC_TAME_GROUP = prove
 (`!p (c:C ring) h g z0 t.
        t IN padic_tame_group (p,c,h,g) z0 <=>
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0`,
  REWRITE_TAC[padic_tame_group; IN_ELIM_THM]);;

let PADIC_TAME_GROUP_INERTIA = prove
 (`!p (c:C ring) h g z0 t.
        t IN padic_tame_group (p,c,h,g) z0 <=>
        t IN padic_inertia_group (p,c,h,g) /\ t z0 = z0`,
  REWRITE_TAC[IN_PADIC_TAME_GROUP; IN_PADIC_INERTIA_GROUP; CONJ_ASSOC]);;

let PADIC_TAME_FIXED = prove
 (`!p (c:C ring) h g z0 x.
        padic_tame_fixed (p,c,h,g) z0 x <=>
        !t. t IN padic_tame_group (p,c,h,g) z0 ==> t x = x`,
  REWRITE_TAC[padic_tame_fixed; IN_PADIC_TAME_GROUP]);;

let PADIC_TAME_CONTEXT_FOLD = prove
 (`!p (c:C ring) h g e z0 R.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\ R <=>
        padic_tame_context (p,c,h,g) e z0 /\ R`,
  REWRITE_TAC[padic_tame_context; GSYM CONJ_ASSOC]);;

let PADIC_TAME_GROUP_FOLD = prove
 (`!p (c:C ring) h g z0 t R.
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\ R <=>
        t IN padic_tame_group (p,c,h,g) z0 /\ R`,
  REWRITE_TAC[IN_PADIC_TAME_GROUP; GSYM CONJ_ASSOC]);;

let PADIC_INERTIA_GROUP_FOLD = prove
 (`!p (c:C ring) h g t R.
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\ R <=>
        t IN padic_inertia_group (p,c,h,g) /\ R`,
  REWRITE_TAC[IN_PADIC_INERTIA_GROUP; GSYM CONJ_ASSOC]);;

(* The rule that restates a theorem of the setting in these terms, the rule  *)
(* for a theorem that has only the five hypotheses on (p,c,h,g), and the     *)
(* same as a tactic for a goal.                                              *)

let PADIC_TAME_FOLD_RULE,PADIC_TAME_FOLD_TAC =
  let r1 = [PADIC_TAME_CONTEXT_FOLD; GSYM padic_tame_context]
  and r2 = [PADIC_TAME_GROUP_FOLD; GSYM IN_PADIC_TAME_GROUP]
  and r3 = [GSYM PADIC_TAME_FIXED]
  and r4 = [PADIC_INERTIA_GROUP_FOLD; GSYM IN_PADIC_INERTIA_GROUP] in
  (fun th ->
    PURE_REWRITE_RULE r4 (PURE_REWRITE_RULE r3
     (PURE_REWRITE_RULE r2 (PURE_REWRITE_RULE r1 th)))),
  (PURE_REWRITE_TAC r1 THEN PURE_REWRITE_TAC r2 THEN
   PURE_REWRITE_TAC r3 THEN PURE_REWRITE_TAC r4);;

let PADIC_TAME_BASE_RULE =
  let lemma = prove
   (`!p (c:C ring) h g e z0 R.
        padic_tame_context (p,c,h,g) e z0 /\ R
        ==> prime p /\ algebraically_closed_field c /\
            algebraic_extension(padic_number_field p,c) h /\
            nonarchimedean_absolute_value c g /\
            (!x. x IN ring_carrier c
                 ==> (g x <= &1 <=>
                      integral_element (padic_integer_ring p,c)
                       (h o padic_integer_inclusion p) x)) /\
            R`,
    REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_context] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]) in
  fun th ->
    let avs = fst(strip_forall(concl th)) in
    let th1 = SPEC_ALL th in
    let rtm = funpow 5 rand (lhand(concl th1)) in
    let lem = ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `e:num`; `z0:C`; rtm] lemma in
    PADIC_TAME_FOLD_RULE
     (GENL (union avs [`e:num`; `z0:C`]) (IMP_TRANS lem th1));;

(* ------------------------------------------------------------------------- *)
(* Sums and differences under a nonarchimedean absolute value.               *)
(* ------------------------------------------------------------------------- *)

let ULTRAMETRIC_ADD_LT = prove
 (`!(c:A ring) g x y b.
        nonarchimedean_absolute_value c g /\
        x IN ring_carrier c /\ y IN ring_carrier c /\ g x < b /\ g y < b
        ==> g(ring_add c x y) < b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `x:A`; `y:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let ULTRAMETRIC_SUB_LT = prove
 (`!(c:A ring) g x y b.
        nonarchimedean_absolute_value c g /\
        x IN ring_carrier c /\ y IN ring_carrier c /\ g x < b /\ g y < b
        ==> g(ring_sub c x y) < b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `x:A`; `y:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let ULTRAMETRIC_ADD_LE = prove
 (`!(c:A ring) g x y b.
        nonarchimedean_absolute_value c g /\
        x IN ring_carrier c /\ y IN ring_carrier c /\ g x <= b /\ g y <= b
        ==> g(ring_add c x y) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `x:A`; `y:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let ULTRAMETRIC_SUB_LE = prove
 (`!(c:A ring) g x y b.
        nonarchimedean_absolute_value c g /\
        x IN ring_carrier c /\ y IN ring_carrier c /\ g x <= b /\ g y <= b
        ==> g(ring_sub c x y) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `x:A`; `y:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* If x and y have absolute value at most r, the difference of their powers  *)
(* of exponent n + 1 is at most |x - y| r^n.                                 *)

let ULTRAMETRIC_POW_SUB_LE = prove
 (`!(c:A ring) g x y r.
        nonarchimedean_absolute_value c g /\ ~(ring_1 c = ring_0 c) /\
        x IN ring_carrier c /\ y IN ring_carrier c /\ g x <= r /\ g y <= r
        ==> !n. g(ring_sub c (ring_pow c x (SUC n)) (ring_pow c y (SUC n))) <=
                g(ring_sub c x y) * r pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `&0 <= (g:A->real) x /\ &0 <= g y /\ &0 <= g(ring_sub c x y)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_MUL_RID; real_pow; REAL_MUL_RID;
                 REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`u:A = ring_pow c x (SUC n)`; `v:A = ring_pow c y (SUC n)`] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier c /\ (v:A) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->real) v <= r pow (SUC n)` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ring_pow] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub c (ring_mul c x u) (ring_mul c y v):A =
    ring_add c (ring_mul c x (ring_sub c u v))
               (ring_mul c (ring_sub c x y) v)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:A) IN ring_carrier c`; `(y:A) IN ring_carrier c`;
      `(u:A) IN ring_carrier c`; `(v:A) IN ring_carrier c`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN
    REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; ABSOLUTE_VALUE_MUL] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `r * ((g:A->real)(ring_sub c x y) * r pow n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_SUB];
      REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The setting: the first facts, the elements of the Galois group, and the   *)
(* elements fixed by the tame group (the tame field).                        *)
(* ------------------------------------------------------------------------- *)

let PTF = PADIC_TAME_FOLD_RULE and PTB = PADIC_TAME_BASE_RULE;;

(* Tactics for the existential goals that MATCH_MP_TAC leaves: each bound    *)
(* variable is instantiated by the variable of its own name; in the second   *)
(* tactic the order e of z0 is instantiated by p^2 - 1.                      *)

let PADIC_TAME_WITNESS_TAC,PADIC_TAME_WITNESS_E_TAC =
  let rec base n =
    let k = String.length n in
    if k > 1 && String.sub n (k - 1) 1 = "'"
    then base(String.sub n 0 (k - 1)) else n in
  let tac ee (asl,w) =
    let n,ty = dest_var(fst(dest_exists w)) in
    let t = if ee && base n = "e" && ty = `:num` then `p EXP 2 - 1`
            else mk_var(base n,ty) in
    EXISTS_TAC t (asl,w) in
  REPEAT(tac false),REPEAT(tac true);;

let ptc_ctx =
  [`p:num`; `c:C ring`;
   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`];;

let PADIC_TAME_CONTEXT_FACTS = prove
 (`!p (c:C ring) h g e z0.
        padic_tame_context (p,c,h,g) e z0
        ==> prime p /\ field c /\ ~(ring_1 c = ring_0 c) /\
            absolute_value c g /\ nonarchimedean_absolute_value c g /\
            z0 IN ring_carrier c /\ ~(z0 = ring_0 c) /\
            &0 < g z0 /\ g z0 < &1 /\ g(ring_1 c) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`])
    (PTF PADIC_TAME_VALUE_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 2]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [padic_tame_context]) THEN
  MP_TAC(ISPECL ptc_ctx PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 2; 6]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
  ASM_REWRITE_TAC[]);;

let PADIC_TAME_CONTEXT_GALOIS = prove
 (`!p (c:C ring) h g e z0 s.
        padic_tame_context (p,c,h,g) e z0 /\
        s IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ring_homomorphism(c,c) s /\
            (!x. x IN ring_carrier c ==> s x IN ring_carrier c) /\
            (!x. x IN ring_carrier c ==> g(s x) = g x) /\
            (!x. inverse s (s x) = x) /\ (!x. s(inverse s x) = x) /\
            inverse s IN
            group_carrier(galois_group(padic_number_field p,c) h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_context] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ptc_ctx PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:C->C` o el 10 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_INVERSE)]);;

(* 0, 1, z0 and the numbers are fixed by the tame group; the fixed elements  *)
(* are closed under the ring operations.                                     *)

let PADIC_TAME_FIXED_CLAUSES = prove
 (`!p (c:C ring) h g z0.
        padic_tame_fixed (p,c,h,g) z0 (ring_0 c) /\
        padic_tame_fixed (p,c,h,g) z0 (ring_1 c) /\
        padic_tame_fixed (p,c,h,g) z0 z0 /\
        (!n. padic_tame_fixed (p,c,h,g) z0 (ring_of_num c n)) /\
        (!x. x IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 x
             ==> padic_tame_fixed (p,c,h,g) z0 (ring_neg c x)) /\
        (!x n. x IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 x
               ==> padic_tame_fixed (p,c,h,g) z0 (ring_pow c x n)) /\
        (!x y. x IN ring_carrier c /\ y IN ring_carrier c /\
               padic_tame_fixed (p,c,h,g) z0 x /\
               padic_tame_fixed (p,c,h,g) z0 y
               ==> padic_tame_fixed (p,c,h,g) z0 (ring_add c x y) /\
                   padic_tame_fixed (p,c,h,g) z0 (ring_sub c x y) /\
                   padic_tame_fixed (p,c,h,g) z0 (ring_mul c x y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_fixed] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                 MATCH_MP RING_HOMOMORPHISM_NEG th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th]));;

let PADIC_TAME_FIXED_INV = prove
 (`!p (c:C ring) h g z0 x.
        field c /\ x IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 x
        ==> padic_tame_fixed (p,c,h,g) z0 (ring_inv c x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_fixed] THEN STRIP_TAC THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[]);;

(* Roots of unity of every order.                                            *)

let PADIC_PRIMITIVE_ROOT_EXISTS = prove
 (`!p (c:C ring) h g e z0 n.
        padic_tame_context (p,c,h,g) e z0 /\ ~(n = 0)
        ==> ?z. z IN ring_carrier c /\ ring_order c z = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_context] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ptc_ctx PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`c:C ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* The assumption that a cocycle has a level, unfolded and put on the goal.  *)

let PADIC_TAME_COCYCLES_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "padic_tame_kummer_cocycles"))
     (concl th))) THEN
  REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM];;

(* ------------------------------------------------------------------------- *)
(* The tame field: the Galois group maps it to itself, its values are powers *)
(* of the value of z0, an element of value at most |z0|^l is a multiple of   *)
(* z0^l by an integer of the tame field, and an element of the Galois group  *)
(* multiplies z0 by an element of absolute value 1.                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_FIXED_GALOIS = prove
 (`!p (c:C ring) h g e z0 s x.
        padic_tame_context (p,c,h,g) e z0 /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        padic_tame_fixed (p,c,h,g) z0 x
        ==> padic_tame_fixed (p,c,h,g) z0 (s x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PADIC_TAME_FIXED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "fix"))) THEN
  X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `s:C->C`; `t:C->C`])
    (PTF PADIC_TAME_GROUP_CONJUGATE)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 GALOIS_GROUP)] THEN
  DISCH_THEN(fun th -> REMOVE_THEN "fix" (MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `s:C->C`) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `s:C->C`])
    PADIC_TAME_CONTEXT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let PADIC_TAME_VALUE_LT_STEP = prove
 (`!p (c:C ring) h g e z0 x l.
        padic_tame_context (p,c,h,g) e z0 /\
        x IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 x /\
        g x < g z0 pow l
        ==> g x <= g z0 pow (l + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  ASM_CASES_TAC `x:C = ring_0 c` THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:C` o el 4 o CONJUNCTS o
    MATCH_MP (PTF PADIC_TAME_VALUE_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST_ALL_TAC) THEN
  UNDISCH_TAC `(g:C->real) z0 zpow n < g z0 pow l` THEN
  REWRITE_TAC[GSYM REAL_ZPOW_NUM; GSYM REAL_NOT_LE] THEN
  ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let PADIC_TAME_LEVEL_FACTOR = prove
 (`!p (c:C ring) h g e z0 w l.
        padic_tame_context (p,c,h,g) e z0 /\
        w IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 w /\
        g w <= g z0 pow l
        ==> ?u. u IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 u /\
                g u <= &1 /\ w = ring_mul c u (ring_pow c z0 l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  SUBGOAL_THEN
   `ring_pow c z0 l IN ring_carrier c /\ ~(ring_pow c z0 l = ring_0 c) /\
    padic_tame_fixed (p,c,h,g) z0 (ring_pow c z0 l) /\
    (g:C->real)(ring_pow c z0 l) = g z0 pow l /\ &0 < g z0 pow l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ABSOLUTE_VALUE_POW;
                 PADIC_TAME_FIXED_CLAUSES; REAL_POW_LT];
    ALL_TAC] THEN
  ABBREV_TAC `q:C = ring_pow c z0 l` THEN
  EXISTS_TAC `ring_mul c w (ring_inv c q):C` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; PADIC_TAME_FIXED_CLAUSES;
               PADIC_TAME_FIXED_INV; ABSOLUTE_VALUE_MUL;
               ABSOLUTE_VALUE_INV] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
    MATCH_MP_TAC(prove
     (`!f w q:A. field f /\ w IN ring_carrier f /\ q IN ring_carrier f /\
                 ~(q = ring_0 f)
                 ==> w = ring_mul f (ring_mul f w (ring_inv f q)) q`,
      FIELD_TAC)) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_TAME_CHARACTER_UNIT = prove
 (`!p (c:C ring) h g e z0 s a.
        padic_tame_context (p,c,h,g) e z0 /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        a IN ring_carrier c /\ s z0 = ring_mul c a z0
        ==> g a = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `s:C->C`])
    PADIC_TAME_CONTEXT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z0:C` o el 2 o CONJUNCTS) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  UNDISCH_TAC `&0 < (g:C->real) z0` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The inertia group and a Frobenius on the pieces of the unit filtration of *)
(* the tame field: for x = 1 + u z0^l an inertia element sg with             *)
(* sg z0 = a z0 has sg x = 1 + a^l u z0^l modulo z0^(l+1), and a Frobenius   *)
(* fr that fixes z0 has fr x = 1 + u^p z0^l modulo z0^(l+1).                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_LEVEL_INERTIA_GEN = prove
 (`!p (c:C ring) h g e z0 l sg a x.
        padic_tame_context (p,c,h,g) e z0 /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
        x IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 x /\
        g(ring_sub c x (ring_1 c)) <= g z0 pow l
        ==> padic_tame_fixed (p,c,h,g) z0 (sg x) /\
            g(ring_sub c (ring_sub c (sg x) (ring_1 c))
                (ring_mul c (ring_pow c a l) (ring_sub c x (ring_1 c)))) <=
            g z0 pow (l + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_PADIC_INERTIA_GROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`])
    PADIC_TAME_CONTEXT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 2]) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`; `a:C`])
    PADIC_TAME_CHARACTER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PADIC_TAME_FIXED_GALOIS THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ((sg:C->C) x) (ring_1 c) = sg(ring_sub c x (ring_1 c))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]);
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `ring_sub c x (ring_1 c):C`; `l:num`])
    PADIC_TAME_LEVEL_FACTOR) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; PADIC_TAME_FIXED_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`; `u:C`])
    PADIC_TAME_FIXED_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(sg:C->C) u IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `ring_sub c ((sg:C->C) u) u`; `0`])
    PADIC_TAME_VALUE_LT_STEP) THEN
  ASM_SIMP_TAC[RING_SUB; PADIC_TAME_FIXED_CLAUSES; real_pow; ADD_CLAUSES;
               REAL_POW_1] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
                 RING_MUL_POW]) THEN
  SUBGOAL_THEN
   `ring_sub c
      (ring_mul c ((sg:C->C) u)
                  (ring_mul c (ring_pow c a l) (ring_pow c z0 l)))
      (ring_mul c (ring_pow c a l) (ring_mul c u (ring_pow c z0 l))) =
    ring_mul c (ring_mul c (ring_pow c a l) (ring_pow c z0 l))
               (ring_sub c (sg u) u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r v u a z:A.
        v IN ring_carrier r /\ u IN ring_carrier r /\
        a IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r (ring_mul r v (ring_mul r a z))
                       (ring_mul r a (ring_mul r u z)) =
            ring_mul r (ring_mul r a z) (ring_sub r v u)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_MUL; RING_POW;
               RING_SUB; REAL_POW_ONE; REAL_MUL_LID] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]);;

let PADIC_TAME_LEVEL_FROBENIUS_GEN = prove
 (`!p (c:C ring) h g e z0 l fr x.
        padic_tame_context (p,c,h,g) e z0 /\
        fr IN group_carrier(galois_group(padic_number_field p,c) h) /\
        fr z0 = z0 /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (fr y) (ring_pow c y p)) < &1) /\
        x IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 x /\
        g(ring_sub c x (ring_1 c)) <= g z0 pow l
        ==> padic_tame_fixed (p,c,h,g) z0 (fr x) /\
            g(ring_sub c
                (ring_mul c (ring_sub c (fr x) (ring_1 c))
                            (ring_pow c z0 (l * (p - 1))))
                (ring_pow c (ring_sub c x (ring_1 c)) p)) <=
            g z0 pow (l * p + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `fr:C->C`])
    PADIC_TAME_CONTEXT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 2]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PADIC_TAME_FIXED_GALOIS THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ((fr:C->C) x) (ring_1 c) = fr(ring_sub c x (ring_1 c))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_pow c z0 l) (ring_pow c z0 (l * (p - 1))):C =
    ring_pow c z0 (l * p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    SPEC_TAC(`p:num`,`q:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[SUC_SUB1; MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `ring_sub c x (ring_1 c):C`; `l:num`])
    PADIC_TAME_LEVEL_FACTOR) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; PADIC_TAME_FIXED_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `fr:C->C`; `u:C`])
    PADIC_TAME_FIXED_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(fr:C->C) u IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `ring_sub c ((fr:C->C) u) (ring_pow c u p)`; `0`])
    PADIC_TAME_VALUE_LT_STEP) THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; PADIC_TAME_FIXED_CLAUSES; real_pow;
               ADD_CLAUSES; REAL_POW_1] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
                 RING_MUL_POW; RING_POW_POW]) THEN
  SUBGOAL_THEN
   `ring_sub c
      (ring_mul c (ring_mul c ((fr:C->C) u) (ring_pow c z0 l))
                  (ring_pow c z0 (l * (p - 1))))
      (ring_mul c (ring_pow c u p) (ring_pow c z0 (l * p))) =
    ring_mul c (ring_sub c (fr u) (ring_pow c u p))
               (ring_pow c z0 (l * p))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r v w z1 z2 zp:A.
        v IN ring_carrier r /\ w IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        zp IN ring_carrier r /\ ring_mul r z1 z2 = zp
        ==> ring_sub r (ring_mul r (ring_mul r v z1) z2) (ring_mul r w zp) =
            ring_mul r (ring_sub r v w) zp`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; RING_MUL; RING_POW;
               RING_SUB] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The integers of the tame field are a discrete valuation ring whose unit   *)
(* groups and ideals are balls. A p-th power of the tame field that is a     *)
(* unit of a level l prime to p, l at most p e/(p - 1), is a unit of level   *)
(* l + 1.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_INTEGERS_DVR = prove
 (`!p (c:C ring) h g e z0.
        padic_tame_context (p,c,h,g) e z0
        ==> ?r m. DVR r /\ maximal_ideal r m /\
                  ring_pow r = ring_pow c /\ ring_sub r = ring_sub c /\
                  ring_of_num r p = ring_of_num c p /\
                  ideal_generated r {ring_of_num c p} = ideal_pow r m e /\
                  (!x. x IN ring_carrier r <=>
                       x IN ring_carrier c /\
                       padic_tame_fixed (p,c,h,g) z0 x /\ g x <= &1) /\
                  (!x. x IN m <=>
                       x IN ring_carrier c /\
                       padic_tame_fixed (p,c,h,g) z0 x /\ g x < &1) /\
                  (!k x. x IN principal_units r m k <=>
                         x IN ring_carrier c /\
                         padic_tame_fixed (p,c,h,g) z0 x /\ g x = &1 /\
                         g(ring_sub c x (ring_1 c)) <= g z0 pow k) /\
                  (!k x. x IN ideal_pow r m k <=>
                         x IN ring_carrier c /\
                         padic_tame_fixed (p,c,h,g) z0 x /\
                         g x <= g z0 pow k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `Mf = {x:C | x IN ring_carrier c /\
                padic_tame_fixed (p,c,h,g) z0 x}` THEN
  ABBREV_TAC
   `Om = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                padic_tame_fixed (p,c,h,g) z0 x}` THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `Mf:C->bool`; `Om:C->bool`])
    PADIC_TAME_FIELD_LEVELS) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [padic_tame_context]) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["Mf"; "Om"] THEN
    REWRITE_TAC[padic_tame_fixed];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 4 ths) THEN
    ASSUME_TAC(el 8 ths) THEN
    X_CHOOSE_THEN `m:C->bool` STRIP_ASSUME_TAC (el 12 ths)) THEN
  MAP_EVERY EXISTS_TAC [`subring_generated c (Om:C->bool)`; `m:C->bool`] THEN
  ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
               RING_OF_NUM_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  EXPAND_TAC "Mf" THEN REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]);;

let PADIC_TAME_LEVEL_PTH_POWER_STEP_GEN = prove
 (`!p (c:C ring) h g e z0 l b.
        padic_tame_context (p,c,h,g) e z0 /\
        b IN ring_carrier c /\ padic_tame_fixed (p,c,h,g) z0 b /\
        ~(p divides l) /\ (p - 1) * l <= p * e /\
        g(ring_sub c (ring_pow c b p) (ring_1 c)) <= g z0 pow l
        ==> g(ring_sub c (ring_pow c b p) (ring_1 c)) <= g z0 pow (l + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z0 pow l < &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(g:C->real) z0 pow 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_pow c b p) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_NEAR_ONE THEN
    EXISTS_TAC `c:C ring` THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) b = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(g:C->real) b`; `p:num`] REAL_POW_EQ_1_IMP) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `b:C`] ABSOLUTE_VALUE_POS) THEN
    UNDISCH_TAC `(g:C->real)(ring_pow c b p) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; PRIME_IMP_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`]) PADIC_TAME_INTEGERS_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:C ring` (X_CHOOSE_THEN `m:C->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:C ring`; `m:C->bool`; `p:num`; `e:num`; `l:num`; `b:C`]
    PRINCIPAL_UNITS_PRIME_POW_LEVEL) THEN
  ASM_SIMP_TAC[RING_POW; PADIC_TAME_FIXED_CLAUSES; REAL_LE_REFL] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The level p n, n below e/(p - 1), is no piece: the residue field is       *)
(* perfect, so a unit of level p n is a p-th power times a unit of level     *)
(* p n + 1.                                                                  *)
(* ------------------------------------------------------------------------- *)

let PADIC_REPRESENTATIVE_TAME_FIXED = prove
 (`!p (c:C ring) h g e z0 z.
        padic_tame_context (p,c,h,g) e z0 /\ z IN ring_carrier c /\
        (z = ring_0 c \/ ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c)
        ==> g z <= &1 /\ padic_tame_fixed (p,c,h,g) z0 z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`z:C`; `e:num`; `z0:C`])
    (PTB PADIC_REPRESENTATIVES_INERTIA_FIXED)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[PADIC_TAME_FIXED; PADIC_TAME_GROUP_INERTIA] THEN
  MESON_TAC[]);;

let IN_PADIC_TAME_KUMMER_LEVEL = prove
 (`!p (c:C ring) h g z0 l x.
        x IN padic_tame_kummer_level (p,c,h,g) z0 l <=>
        ?a b. a IN ring_carrier c /\ b IN ring_carrier c /\
              ~(b = ring_0 c) /\
              padic_tame_fixed (p,c,h,g) z0 a /\
              padic_tame_fixed (p,c,h,g) z0 b /\
              g(ring_sub c a (ring_1 c)) <= g z0 pow l /\
              x = ring_mul c a (ring_pow c b p)`,
  REWRITE_TAC[padic_tame_kummer_level; IN_ELIM_THM; padic_tame_fixed;
              TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM; GSYM CONJ_ASSOC]);;

let PADIC_TAME_KUMMER_LEVEL_STEP_MULTIPLE = prove
 (`!p (c:C ring) h g e z0 n.
        padic_tame_context (p,c,h,g) e z0 /\ ~(n = 0) /\ (p - 1) * n < e
        ==> padic_tame_kummer_level (p,c,h,g) z0 (p * n) SUBSET
            padic_tame_kummer_level (p,c,h,g) z0 (p * n + 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_PADIC_TAME_KUMMER_LEVEL] THEN
  X_GEN_TAC `x:C` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  SUBGOAL_THEN `(g:C->real) z0 pow (p * n) < &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(g:C->real) z0 pow 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`; MULT_EQ_0] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      ASM_REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) a = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_NEAR_ONE THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`]) PADIC_TAME_INTEGERS_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:C ring` (X_CHOOSE_THEN `m:C->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:C ring`; `m:C->bool`; `p:num`; `e:num`; `n:num`; `a:C`]
    PRINCIPAL_UNITS_PRIME_ROOT_LOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL (ptc_ctx @ [`y:C`; `e:num`; `z0:C`])
      (PTB PADIC_UNIT_BALL_RESIDUE_PTH_POWER)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:C` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `z:C`])
      PADIC_REPRESENTATIVE_TAME_FIXED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `z:C` THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; PADIC_TAME_FIXED_CLAUSES] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c z p:C`; `y:C`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(x1:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(g:C->real)(ring_0 c) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c x1 p IN ring_carrier c /\ ~(ring_pow c x1 p = ring_0 c) /\
    padic_tame_fixed (p,c,h,g) z0 (ring_pow c x1 p) /\
    (g:C->real)(ring_pow c x1 p) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; PADIC_TAME_FIXED_CLAUSES;
                 ABSOLUTE_VALUE_POW; REAL_POW_ONE];
    ALL_TAC] THEN
  ABBREV_TAC `w:C = ring_pow c x1 p` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul c a (ring_inv c w):C`; `ring_mul c b x1:C`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; PADIC_TAME_FIXED_CLAUSES;
               PADIC_TAME_FIXED_INV; RING_MUL_POW] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub c (ring_mul c a (ring_inv c w)) (ring_1 c):C =
      ring_mul c (ring_sub c a w) (ring_inv c w)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(prove
       (`!f a w:A. field f /\ a IN ring_carrier f /\ w IN ring_carrier f /\
                   ~(w = ring_0 f)
                   ==> ring_sub f (ring_mul f a (ring_inv f w)) (ring_1 f) =
                       ring_mul f (ring_sub f a w) (ring_inv f w)`,
        FIELD_TAC)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_SUB; RING_INV;
                 REAL_INV_1; REAL_MUL_RID] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `a:C`; `w:C`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(prove
     (`!f a v w:A. field f /\ a IN ring_carrier f /\ v IN ring_carrier f /\
                   w IN ring_carrier f /\ ~(w = ring_0 f)
                   ==> ring_mul f a v =
                       ring_mul f (ring_mul f a (ring_inv f w))
                                  (ring_mul f v w)`,
      FIELD_TAC)) THEN
    ASM_SIMP_TAC[RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The same at e = p^2 - 1, in the terms of the setting written out.         *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TOP_ARITH = prove
 (`!p l. 2 <= p /\ l < p EXP 2 + p ==> (p - 1) * l <= p * (p EXP 2 - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?q. p = q + 1` (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `p - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB] THEN
  SUBGOAL_THEN
   `(q + 1) EXP 2 - 1 = q * q + 2 * q /\
    (q + 1) EXP 2 + (q + 1) = q * q + 3 * q + 2`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [REWRITE_TAC[EXP_2] THEN ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `q * (q * q + 3 * q + 2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ARITH_TAC]);;

let PADIC_TAME_LOW_ARITH = prove
 (`!p. 2 <= p ==> (p - 1) * p < p EXP 2 - 1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?q. p = q + 2` (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `p - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(q + 2) - 1 = q + 1` SUBST1_TAC THENL
   [ARITH_TAC; REWRITE_TAC[EXP_2] THEN ARITH_TAC]);;

let PADIC_TAME_UC_TAC th =
  MATCH_MP_TAC th THEN PADIC_TAME_WITNESS_E_TAC THEN
  ASM_REWRITE_TAC[padic_tame_context] THEN
  ASM_SIMP_TAC[PRIME_TAME_LEVEL_ARITH];;

let PADIC_TAME_KUMMER_LEVEL_STEP_P = prove
 (`!p (c:C ring) h g z0.
 prime p /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\ ~(p = 2) /\
 z0 IN ring_carrier c /\ ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p
 ==> (padic_tame_kummer_level (p,c,h,g) z0 (p EXP 2)) SUBSET
     (padic_tame_kummer_level (p,c,h,g) z0 (p EXP 2 + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[EXP_2] THEN
  PADIC_TAME_UC_TAC PADIC_TAME_KUMMER_LEVEL_STEP_MULTIPLE THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; PADIC_TAME_LOW_ARITH; PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* Crossed homomorphisms at the powers of an element s: c(s^n) is the sum of *)
(* the s^j c(s), j < n. The sum of the s^j x, j < n, is n x when s fixes x,  *)
(* and it is fixed by s when s^n fixes x.                                    *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_POW_SUM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c s n.
        group_module r G M act /\ c IN crossed_homomorphisms G M act /\
        s IN group_carrier G
        ==> c(group_pow G s n) =
            group_sum (FST M) {j | j < n}
                      (\j. act (group_pow G s j) (c s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(REWRITE_RULE[crossed_homomorphisms;
                                            IN_ELIM_THM] th))
   ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(M:B group#(A->B->B))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (act:K->B->B) (group_pow G s j) ((c:K->B) s) IN
        group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS] THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISM_ID THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `act:K->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (s:K) (SUC n) = group_mul G (group_pow G s n) s`
  SUBST1_TAC THENL
   [REWRITE_TAC[ADD1] THEN ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `\j. (act:K->B->B) (group_pow G s j) ((c:K->B) s)`; `n:num`]
   ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  ASM_REWRITE_TAC[GROUP_SUM]);;

let GROUP_MODULE_POW_SUM_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x n.
        group_module r G M act /\ s IN group_carrier G /\
        x IN group_carrier(FST M) /\ act s x = x
        ==> group_sum (FST M) {j | j < n} (\j. act (group_pow G s j) x) =
            group_pow (FST M) x n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(M:B group#(A->B->B))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (act:K->B->B) (group_pow G s j) x = x` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; GROUP_POW]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B))) {j:num | j < n} (\j. (x:B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_CONST THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_POW_SUM_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x n.
        group_module r G M act /\ s IN group_carrier G /\
        x IN group_carrier(FST M) /\ act (group_pow G s n) x = x
        ==> act s (group_sum (FST M) {j | j < n}
                             (\j. act (group_pow G s j) x)) =
            group_sum (FST M) {j | j < n} (\j. act (group_pow G s j) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(M:B group#(A->B->B))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (act:K->B->B) (group_pow G s j) x IN
        group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (act:K->B->B) s
         (group_sum (FST(M:B group#(A->B->B))) {j | j < m}
                    (\j. act (group_pow G s j) x)) =
        group_sum (FST M) {j | j < m} (\j. act (group_pow G s (SUC j)) x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`;
      `\j. (act:K->B->B) (group_pow G s j) (x:B)`; `m:num`]
     ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`;
      `\j. (act:K->B->B) (group_pow G s (SUC j)) (x:B)`; `m:num`]
     ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [group_pow] THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `\j. (act:K->B->B) (group_pow G s j) (x:B)`; `n:num`]
   ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `\j. (act:K->B->B) (group_pow G s j) (x:B)`; `n:num`]
   ABELIAN_GROUP_SUM_NUMSEG_LT_SUC_SHIFT) THEN
  ASM_SIMP_TAC[group_pow] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_SUM]);;

(* The elements where a crossed homomorphism vanishes are a subgroup; if it  *)
(* vanishes on a set n stable under conjugation, its values are fixed by n.  *)

let CROSSED_HOMOMORPHISM_VANISHING_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act /\ c IN crossed_homomorphisms G M act
        ==> {t | t IN group_carrier G /\ c t = group_id(FST M)}
            subgroup_of G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(REWRITE_RULE[crossed_homomorphisms;
                                            IN_ELIM_THM] th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_MUL_LID] THEN
  X_GEN_TAC `t:K` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:K->B)(group_inv G t) IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) t ((c:K->B)(group_inv G t)) =
    group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul (FST(M:B group#(A->B->B))) ((c:K->B) t)
                ((act:K->B->B) t (c(group_inv G t)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID];
      TRANS_TAC EQ_TRANS `(c:K->B)(group_mul G t (group_inv G t))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV];
        ASM_SIMP_TAC[GROUP_MUL_RINV]]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(act:K->B->B) (group_mul G (group_inv G t) t)
                  ((c:K->B)(group_inv G t))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_LINV]; ASM_SIMP_TAC[GROUP_INV]]);;

let CROSSED_HOMOMORPHISM_VANISHING_NORMAL_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c n.
        group_module r G M act /\ c IN crossed_homomorphisms G M act /\
        (!h. h IN n ==> h IN group_carrier G /\ c h = group_id(FST M)) /\
        (!h t. h IN n /\ t IN group_carrier G
               ==> group_mul G (group_inv G t) (group_mul G h t) IN n)
        ==> !h t. h IN n /\ t IN group_carrier G ==> act h (c t) = c t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th ->
      let th' = REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] th in
      LABEL_TAC "cc" (CONJUNCT1(CONJUNCT2 th')) THEN
      LABEL_TAC "cm" (CONJUNCT2(CONJUNCT2 th')))
   (CONJUNCTS_THEN2 (LABEL_TAC "van") (LABEL_TAC "nor")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MAP_EVERY X_GEN_TAC [`h:K`; `t:K`] THEN STRIP_TAC THEN
  USE_THEN "van" (MP_TAC o SPEC `h:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "nor" (MP_TAC o SPECL [`h:K`; `t:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "van" (MP_TAC o SPEC
   `group_mul G (group_inv G t) (group_mul G (h:K) t)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC EQ_TRANS `(c:K->B)(group_mul G h t)` THEN CONJ_TAC THENL
   [USE_THEN "cm" (MP_TAC o SPECL [`h:K`; `t:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G h t =
    group_mul G t (group_mul G (group_inv G t) (group_mul G (h:K) t))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "cm" (MP_TAC o SPECL
   [`t:K`; `group_mul G (group_inv G t) (group_mul G (h:K) t)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* The continuous crossed homomorphisms that vanish on a set are a           *)
(* submodule.                                                                *)

let SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS_VANISHING = prove
 (`!r G top (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\ topological_group G top /\
        s SUBSET group_carrier G
        ==> submodule r (product_module (group_carrier G) (\g. M))
              {z | z IN continuous_crossed_homomorphisms G top M act /\
                   !t. t IN s ==> z t = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
    `act:K->B->B`] SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID;
               MODULE_SMUL_ID_GEN]);;

(* For s and f in the group and a scalar a, the map z |-> a z(s) + the sum   *)
(* of the s^j z(f), j < n, is linear on every submodule of the functions on  *)
(* the group.                                                                *)

let MODULE_HOMOMORPHISM_EVALUATION_POW_SUM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) L s f a n.
        group_module r G M act /\ s IN group_carrier G /\
        f IN group_carrier G /\ a IN ring_carrier r
        ==> module_homomorphism r
             ((subgroup_generated
                (FST(product_module (group_carrier G) (\g. M))) L,
               SND(product_module (group_carrier G) (\g. M))),M)
             (\z. group_mul (FST M) (SND M a (z s))
                    (group_sum (FST M) {j | j < n}
                               (\j. act (group_pow G s j) (z f))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_module]) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
  ABBREV_TAC
   `P = product_module (group_carrier (G:K group))
                       (\g:K. (M:B group#(A->B->B)))` THEN
  SUBGOAL_THEN
   `module_homomorphism r (P,(M:B group#(A->B->B))) (\z:K->B. z (s:K)) /\
    module_homomorphism r (P,M) (\z:K->B. z (f:K))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `group_carrier (G:K group)`;
        `\g:K. (M:B group#(A->B->B))`; `s:K`]
       MODULE_HOMOMORPHISM_PRODUCT_PROJECTION);
      MP_TAC(ISPECL
       [`r:A ring`; `group_carrier (G:K group)`;
        `\g:K. (M:B group#(A->B->B))`; `f:K`]
       MODULE_HOMOMORPHISM_PRODUCT_PROJECTION)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (M,M)
     (\y. group_sum (FST(M:B group#(A->B->B))) {j | j < n}
                    (\j. (act:K->B->B) (group_pow G s j) y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
      `\j. (act:K->B->B) (group_pow G s j)`; `{j:num | j < n}`]
     MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(P:(K->B)group#(A->(K->B)->(K->B)))`;
    `SND(P:(K->B)group#(A->(K->B)->(K->B)))`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `SND(M:B group#(A->B->B)) a o (\z:K->B. z (s:K))`;
    `(\y. group_sum (FST(M:B group#(A->B->B))) {j | j < n}
                    (\j. (act:K->B->B) (group_pow G s j) y)) o
     (\z:K->B. z (f:K))`]
   MODULE_HOMOMORPHISM_GROUP_MUL) THEN
  REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `M:B group#(A->B->B)` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN]);;

(* The algebraic heart of the count of the cocycles that vanish on the tame  *)
(* group. Let n be invertible in the field r and S(x) the sum of the s^j x,  *)
(* j < n. If S(x) = 0, s^n fixes y and n x + S(y) = 0, then x = 0, and y = 0 *)
(* if s fixes y: s fixes S(y), hence n x and x, so that S(x) = n x.          *)

let GROUP_MODULE_POW_SUM_KERNEL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s n x y.
        field r /\ group_module r G M act /\
        ~(ring_of_num r n = ring_0 r) /\ s IN group_carrier G /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
        group_sum (FST M) {j | j < n} (\j. act (group_pow G s j) x) =
        group_id(FST M) /\
        act (group_pow G s n) y = y /\
        group_mul (FST M) (SND M (ring_of_num r n) x)
          (group_sum (FST M) {j | j < n} (\j. act (group_pow G s j) y)) =
        group_id(FST M)
        ==> x = group_id(FST M) /\
            (act s y = y ==> y = group_id(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cj))
     ["mod",0; "acl",1; "ainv",5; "asmul",7]) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`n:num`; `x:B`] th) THEN
    MP_TAC(SPECL [`n:num`; `y:B`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a:A = ring_of_num r n` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit r (a:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC
   `w:B = group_sum (FST(M:B group#(A->B->B))) {j | j < n}
                    (\j. (act:K->B->B) (group_pow G s j) y)` THEN
  SUBGOAL_THEN
   `(w:B) IN group_carrier(FST(M:B group#(A->B->B))) /\
    (act:K->B->B) s w = w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[GROUP_SUM] THEN
    MATCH_MP_TAC GROUP_MODULE_POW_SUM_ACTION THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (M:B group#(A->B->B)) (a:A) x IN group_carrier(FST M)`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (FST(M:B group#(A->B->B))) w = SND M (a:A) x`
  (LABEL_TAC "inv") THENL [ASM_SIMP_TAC[GROUP_RINV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) s x = x` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `a:A`; `(act:K->B->B) s x`; `x:B`]
     MODULE_SMUL_UNIT_EQ_GEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `(act:K->B->B) s (SND (M:B group#(A->B->B)) (a:A) x)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "asmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "inv" (SUBST1_TAC o SYM) THEN
      USE_THEN "ainv" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `x:B = group_id(FST(M:B group#(A->B->B)))` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `a:A`; `x:B`]
      MODULE_SMUL_UNIT_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `s:K`; `x:B`; `n:num`] GROUP_MODULE_POW_SUM_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `w:B = group_id(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [REMOVE_THEN "inv" MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_ID; GROUP_INV_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `a:A`; `y:B`]
    MODULE_SMUL_UNIT_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `s:K`; `y:B`; `n:num`] GROUP_MODULE_POW_SUM_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The inertia group is the tame group of the uniformizer p itself: it is a  *)
(* normal subgroup. The tame character on the powers of an inertia element,  *)
(* and the inertia group as the product of the powers of one element whose   *)
(* character has order e with the tame group.                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_GROUP_TAME = prove
 (`!p (c:C ring) h g e z0.
        padic_tame_context (p,c,h,g) e z0
        ==> padic_tame_context (p,c,h,g) 1 (ring_of_num c p) /\
            padic_tame_group (p,c,h,g) (ring_of_num c p) =
            padic_inertia_group (p,c,h,g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
    REWRITE_TAC[padic_tame_context] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW_1; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    REWRITE_TAC[EXTENSION; IN_PADIC_TAME_GROUP; IN_PADIC_INERTIA_GROUP] THEN
    X_GEN_TAC `t:C->C` THEN
    ASM_CASES_TAC
     `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])]);;

let PADIC_INERTIA_GROUP_SUBGROUP = prove
 (`!p (c:C ring) h g e z0.
        padic_tame_context (p,c,h,g) e z0
        ==> padic_inertia_group (p,c,h,g) subgroup_of
            galois_group(padic_number_field p,c) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PADIC_INERTIA_GROUP_TAME) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (PTF PADIC_TAME_GROUP_SUBGROUP)) THEN
  ASM_REWRITE_TAC[SET_RULE `{t:C->C | t IN s} = s`]);;

let PADIC_INERTIA_GROUP_CONJUGATE = prove
 (`!p (c:C ring) h g e z0 s t.
        padic_tame_context (p,c,h,g) e z0 /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        t IN padic_inertia_group (p,c,h,g)
        ==> group_mul (galois_group(padic_number_field p,c) h)
              (group_inv (galois_group(padic_number_field p,c) h) s)
              (group_mul (galois_group(padic_number_field p,c) h) t s) IN
            padic_inertia_group (p,c,h,g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP PADIC_INERTIA_GROUP_TAME)
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`1`; `ring_of_num (c:C ring) p`; `s:C->C`; `t:C->C`])
    (PTF PADIC_TAME_GROUP_CONJUGATE)) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_TAME_CHARACTER_POW = prove
 (`!p (c:C ring) h g e z0 sg a n.
        padic_tame_context (p,c,h,g) e z0 /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ ring_pow c a e = ring_1 c /\
        sg z0 = ring_mul c a z0
        ==> group_pow (galois_group(padic_number_field p,c) h) sg n IN
            padic_inertia_group (p,c,h,g) /\
            group_pow (galois_group(padic_number_field p,c) h) sg n z0 =
            ring_mul c (ring_pow c a n) z0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PADIC_INERTIA_GROUP_SUBGROUP) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; ring_pow; GALOIS_GROUP; I_THM; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (galois_group(padic_number_field p,(c:C ring)) h) sg n IN
    padic_inertia_group (p,c,h,g)`
  (fun th -> FIRST_X_ASSUM(ASSUME_TAC o C MP th)) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
  REWRITE_TAC[group_pow; ring_pow; CONJUNCT2(CONJUNCT2 GALOIS_GROUP);
              o_THM] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `sg:C->C`;
     `group_pow (galois_group(padic_number_field p,(c:C ring)) h)
                (sg:C->C) n`; `a:C`; `ring_pow c (a:C) n`])
    (PTF PADIC_TAME_CHARACTER_MUL)) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]);;

let PADIC_INERTIA_GROUP_POW_TAME = prove
 (`!p (c:C ring) h g e z0 sg a t.
        padic_tame_context (p,c,h,g) e z0 /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ ring_order c a = e /\
        sg z0 = ring_mul c a z0 /\
        t IN padic_inertia_group (p,c,h,g)
        ==> ?j u. u IN padic_tame_group (p,c,h,g) z0 /\
                  t = group_mul (galois_group(padic_number_field p,c) h)
                       (group_pow (galois_group(padic_number_field p,c) h)
                                  sg j) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PADIC_INERTIA_GROUP_SUBGROUP) THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (a:C) e = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`; `a:C`])
    PADIC_TAME_CHARACTER_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pow") THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `t:C->C`])
    (PTF PADIC_TAME_CHARACTER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:C ring`; `a:C`; `e:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `b:C`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC
   `s = group_pow (galois_group(padic_number_field p,(c:C ring)) h)
                  (sg:C->C) j` THEN
  SUBGOAL_THEN
   `(s:C->C) IN padic_inertia_group (p,c,h,g) /\
    s z0 = ring_mul c b z0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN USE_THEN "pow" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:C->C) IN group_carrier(galois_group(padic_number_field p,c) h) /\
    (t:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_PADIC_INERTIA_GROUP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`j:num`;
    `group_mul (galois_group(padic_number_field p,(c:C ring)) h)
       (group_inv (galois_group(padic_number_field p,c) h) s) (t:C->C)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[PADIC_TAME_GROUP_INERTIA] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
    SUBGOAL_THEN `(t:C->C) z0 = (s:C->C) z0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `s:C->C`])
      PADIC_TAME_CONTEXT_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]);
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The cocycles that vanish on the tame group. Let sg be an inertia element  *)
(* whose tame character has order e and f an element that generates the      *)
(* Galois group with the inertia group as a profinite group. The linear map  *)
(* z |-> e z(sg) + the sum of the sg^j z(f), j < e, of these cocycles into   *)
(* the module is injective: if it kills z then z(sg) = 0, so z vanishes on   *)
(* the inertia group, z(f) is fixed by the inertia group, hence z(f) = 0,    *)
(* and z vanishes on an open subgroup that contains the inertia group and f. *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_TRIVIAL_COCYCLES_DIMENSION_GEN = prove
 (`!p (c:C ring) h g e z0 (k:K ring) (M:B group#(K->B->B)) act.
        padic_tame_context (p,c,h,g) e z0 /\
        field k /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act /\
        FINITE(group_carrier(FST M))
        ==> submodule k
              (product_module
                (group_carrier(galois_group(padic_number_field p,c) h))
                (\t. M))
              {z | z IN continuous_crossed_homomorphisms
                          (galois_group(padic_number_field p,c) h)
                          (krull_topology(padic_number_field p,c) h) M act /\
                   !t. t IN padic_tame_group (p,c,h,g) z0
                       ==> z t = group_id(FST M)} /\
            finitely_generated_module k
              (subgroup_generated
                (FST(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M)))
                {z | z IN continuous_crossed_homomorphisms
                            (galois_group(padic_number_field p,c) h)
                            (krull_topology(padic_number_field p,c) h)
                            M act /\
                     !t. t IN padic_tame_group (p,c,h,g) z0
                         ==> z t = group_id(FST M)},
               SND(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M))) /\
            module_dimension k
              (subgroup_generated
                (FST(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M)))
                {z | z IN continuous_crossed_homomorphisms
                            (galois_group(padic_number_field p,c) h)
                            (krull_topology(padic_number_field p,c) h)
                            M act /\
                     !t. t IN padic_tame_group (p,c,h,g) z0
                         ==> z t = group_id(FST M)},
               SND(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M))) <=
            module_dimension k M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cj))
     ["mod",0; "acl",1; "amul",3; "azero",6]) THEN
  ABBREV_TAC
   `Z0 = {z | z IN continuous_crossed_homomorphisms
                     (galois_group(padic_number_field p,(c:C ring)) h)
                     (krull_topology(padic_number_field p,c) h)
                     (M:B group#(K->B->B)) act /\
              !t. t IN padic_tame_group (p,c,h,g) z0
                  ==> z t = group_id(FST M)}` THEN
  ABBREV_TAC
   `P = product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\t:C->C. (M:B group#(K->B->B)))` THEN
  SUBGOAL_THEN
   `submodule k (P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))
                (Z0:((C->C)->B)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Z0"] THEN
    MATCH_MP_TAC SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS_VANISHING THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; SUBSET;
                    IN_PADIC_TAME_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN Z0
        ==> z IN crossed_homomorphisms
                   (galois_group(padic_number_field p,(c:C ring)) h)
                   (M:B group#(K->B->B)) act /\
            (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                 ==> z t IN group_carrier(FST M)) /\
            (!t. t IN padic_tame_group (p,c,h,g) z0
                 ==> z t = group_id(FST M)) /\
            (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                 ==> ?v. open_in (krull_topology(padic_number_field p,c) h)
                                 v /\
                         t IN v /\ !s. s IN v ==> z s = z t)`
  (LABEL_TAC "z0") THENL
   [EXPAND_TAC "Z0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS;
             TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
     [crossed_homomorphisms]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e = 0) /\ ~(ring_of_num (k:K ring) e = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MESON_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `e:num`])
    PADIC_PRIMITIVE_ROOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow c (a:C) e = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `a:C`])
    (PTF PADIC_TAME_CHARACTER_ONTO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_PADIC_INERTIA_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`; `a:C`])
    PADIC_TAME_CHARACTER_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pow") THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
  DISCH_THEN(fun raw ->
    MP_TAC(ISPECL ptc_ctx PADIC_GALOIS_INERTIA_FROBENIUS_OPEN_SUBGROUP) THEN
    REWRITE_TAC[raw]) THEN
  PURE_REWRITE_TAC[GSYM IN_PADIC_INERTIA_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob"))) THEN
  ABBREV_TAC
   `phz = \z:(C->C)->B.
        group_mul (FST(M:B group#(K->B->B)))
         (SND M (ring_of_num k e) (z (sg:C->C)))
         (group_sum (FST M) {j | j < e}
           (\j. (act:(C->C)->B->B)
                 (group_pow (galois_group(padic_number_field p,(c:C ring)) h)
                            sg j)
                 (z (f:C->C))))` THEN
  SUBGOAL_THEN
   `module_homomorphism k
     ((subgroup_generated
        (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) Z0,
       SND P),(M:B group#(K->B->B))) (phz:((C->C)->B)->B)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["phz"; "P"] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EVALUATION_POW_SUM THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN Z0 /\
        (phz:((C->C)->B)->B) z = group_id(FST(M:B group#(K->B->B)))
        ==> !t. t IN group_carrier(galois_group(padic_number_field p,
                                                 (c:C ring)) h)
                ==> z t = group_id(FST M)`
  (LABEL_TAC "ker") THENL
   [X_GEN_TAC `z:(C->C)->B` THEN STRIP_TAC THEN
    USE_THEN "z0" (MP_TAC o SPEC `z:(C->C)->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zc")
     (CONJUNCTS_THEN2 (LABEL_TAC "zh") (LABEL_TAC "zo")))) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
      `M:B group#(K->B->B)`; `act:(C->C)->B->B`; `z:(C->C)->B`;
      `padic_tame_group (p,(c:C ring),h,g) z0`]
     CROSSED_HOMOMORPHISM_VANISHING_NORMAL_FIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `u:C->C` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[IN_PADIC_TAME_GROUP];
        MAP_EVERY X_GEN_TAC [`u:C->C`; `t:C->C`] THEN STRIP_TAC THEN
        MATCH_MP_TAC(PTF PADIC_TAME_GROUP_CONJUGATE) THEN
        EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(LABEL_TAC "fix")] THEN
    SUBGOAL_THEN
     `(z:(C->C)->B) sg IN group_carrier(FST(M:B group#(K->B->B))) /\
      z (f:C->C) IN group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (galois_group(padic_number_field p,(c:C ring)) h) sg e IN
      padic_tame_group (p,c,h,g) z0`
    ASSUME_TAC THENL
     [REWRITE_TAC[PADIC_TAME_GROUP_INERTIA] THEN
      USE_THEN "pow" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
      `M:B group#(K->B->B)`; `act:(C->C)->B->B`; `sg:C->C`; `e:num`;
      `(z:(C->C)->B) sg`; `(z:(C->C)->B) f`]
     GROUP_MODULE_POW_SUM_KERNEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
          `M:B group#(K->B->B)`; `act:(C->C)->B->B`; `z:(C->C)->B`;
          `sg:C->C`; `e:num`] CROSSED_HOMOMORPHISM_POW_SUM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "zh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `(phz:((C->C)->B)->B) z = group_id(FST(M:B group#(K->B->B)))` THEN
        EXPAND_TAC "phz" THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yz")) THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
      `M:B group#(K->B->B)`; `act:(C->C)->B->B`; `z:(C->C)->B`]
     CROSSED_HOMOMORPHISM_VANISHING_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `kz = {t | t IN group_carrier
                      (galois_group(padic_number_field p,(c:C ring)) h) /\
                (z:(C->C)->B) t = group_id(FST(M:B group#(K->B->B)))}` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!t. t IN padic_inertia_group (p,(c:C ring),h,g) ==> t IN kz`
    (LABEL_TAC "ik") THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`e:num`; `z0:C`; `sg:C->C`; `a:C`; `t:C->C`])
        PADIC_INERTIA_GROUP_POW_TAME) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:C->C`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "kz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "kz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_PADIC_TAME_GROUP]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:C->C) IN kz` ASSUME_TAC THENL
     [EXPAND_TAC "kz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "yz" MATCH_MP_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `f:C->C`; `sg:C->C`])
        PADIC_INERTIA_GROUP_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        USE_THEN "ik" (MP_TAC o C MATCH_MP th)) THEN
      EXPAND_TAC "kz" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`sg:C->C`; `f:C->C`] o CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`f:C->C`;
        `group_mul (galois_group(padic_number_field p,(c:C ring)) h)
          (group_inv (galois_group(padic_number_field p,c) h) f)
          (group_mul (galois_group(padic_number_field p,c) h) sg f)`] o
        CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                   GROUP_MUL_LID; GROUP_MUL_RID] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "azero" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL_LID]) THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    USE_THEN "frob" (MP_TAC o SPEC `kz:(C->C)->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
      X_GEN_TAC `t:C->C` THEN EXPAND_TAC "kz" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "zo" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:(C->C)->bool` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      MP_TAC(ISPECL
       [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `padic_number_field p`; `c:C ring`]
       TOPOLOGICAL_GROUP_KRULL_TOPOLOGY) THEN
      REWRITE_TAC[topological_group] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      EXPAND_TAC "kz" THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) Z0) = Z0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN Z0 /\
        (phz:((C->C)->B)->B) z = group_id(FST(M:B group#(K->B->B)))
        ==> z = group_id(subgroup_generated
                  (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B))))
                  Z0)`
  (LABEL_TAC "inj") THENL
   [X_GEN_TAC `z:(C->C)->B` THEN STRIP_TAC THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP] THEN
    USE_THEN "ker" (MP_TAC o SPEC `z:(C->C)->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "z0" (MP_TAC o SPEC `z:(C->C)->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:C->C` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (subgroup_generated
               (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) Z0,
              SND P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR] THEN
    EXPAND_TAC "P" THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  SUBGOAL_THEN `FINITE(Z0:((C->C)->B)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`phz:((C->C)->B)->B`; `Z0:((C->C)->B)->bool`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated
          (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) Z0`;
        `FST(M:B group#(K->B->B))`; `phz:((C->C)->B)->B`]
       GROUP_MONOMORPHISM_ALT) THEN
      REWRITE_TAC[group_monomorphism] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      REWRITE_TAC[FST] THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "inj" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(M:B group#(K->B->B)))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      REWRITE_TAC[FST; GROUP_HOMOMORPHISM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (subgroup_generated
       (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) Z0,
      SND P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `subgroup_generated
      (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) Z0`;
    `SND(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))`;
    `FST(M:B group#(K->B->B))`; `SND(M:B group#(K->B->B))`;
    `phz:((C->C)->B)->B`] MODULE_DIMENSION_KERNEL_TRIVIAL_LE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "inj" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
  ASM_REWRITE_TAC[]);;

let PADIC_TAME_TRIVIAL_COCYCLES_DIMENSION = prove
 (`!p (c:C ring) h g e z0 (k:K ring) (M:B group#(K->B->B)) act.
 prime p /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\
 ~(p divides e) /\ z0 IN ring_carrier c /\
 ring_pow c z0 e = ring_of_num c p /\
 field k /\ ring_char k = p /\
 discrete_group_module k (galois_group(padic_number_field p,c) h)
   (krull_topology(padic_number_field p,c) h) M act /\
 FINITE(group_carrier(FST M))
 ==> submodule k (product_module
   (group_carrier(galois_group(padic_number_field p,c) h)) (\t. (M:B
   group#(K->B->B)))) {z | z IN continuous_crossed_homomorphisms
   (galois_group(padic_number_field p,c) h) (krull_topology(padic_number_field
   p,c) h) (M:B group#(K->B->B)) act /\
      !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 ==> z t = group_id(FST
         (M:B group#(K->B->B)))} /\
     finitely_generated_module k
       (subgroup_generated (FST (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t. (M:B
         group#(K->B->B))))) {z | z IN continuous_crossed_homomorphisms
         (galois_group(padic_number_field p,c) h)
         (krull_topology(padic_number_field p,c) h) (M:B group#(K->B->B)) act
         /\
      !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 ==> z t = group_id(FST
         (M:B group#(K->B->B)))},SND (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t. (M:B
         group#(K->B->B))))) /\
     module_dimension k
       (subgroup_generated (FST (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t. (M:B
         group#(K->B->B))))) {z | z IN continuous_crossed_homomorphisms
         (galois_group(padic_number_field p,c) h)
         (krull_topology(padic_number_field p,c) h) (M:B group#(K->B->B)) act
         /\
      !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 ==> z t = group_id(FST
         (M:B group#(K->B->B)))},SND (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t. (M:B
         group#(K->B->B))))) <=
     module_dimension k M`,
  REPEAT GEN_TAC THEN PADIC_TAME_FOLD_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PADIC_TAME_TRIVIAL_COCYCLES_DIMENSION_GEN THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The top of the chain. A unit of the top level p e1 of the tame field,     *)
(* e = (p - 1) e1, is a p-th power there; so the Kummer elements of a        *)
(* cocycle of that level lie in the tame field, its characters are trivial   *)
(* on its values on the tame group, and it vanishes on the tame group.       *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_KUMMER_COCYCLES_TOP_GEN = prove
 (`!p (c:C ring) h g e1 z0 (k:K ring) (M:B group#(K->B->B)) ac z t.
        padic_tame_context (p,c,h,g) ((p - 1) * e1) z0 /\ ~(p divides e1) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        finitely_generated_module k M /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 (p * e1) M ac /\
        t IN padic_tame_group (p,c,h,g) z0
        ==> z t = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(K->B->B)))
        ==> group_pow (FST M) x p = group_id(FST M)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `p:num`)) THEN
    MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  PADIC_TAME_COCYCLES_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lz")) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (z:(C->C)->B) s IN group_carrier(FST(M:B group#(K->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN continuous_crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (krull_topology(padic_number_field p,c) h)
        (M:B group#(K->B->B)) ac` THEN
    SIMP_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
             IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(t:C->C) IN padic_tame_group (p,c,h,g) z0` THEN
    SIMP_TAC[IN_PADIC_TAME_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p - 1) divides ((p - 1) * e1)` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_CHARACTERS_SEPARATE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `c:C ring`; `p:num`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PADIC_PRIMITIVE_ROOT_EXISTS THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `(p - 1) * e1`; `z0:C`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `chi:B->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`(p - 1) * e1`; `z0:C`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `z:(C->C)->B`; `chi:B->C`]) (PTF PADIC_TAME_KUMMER_ELEMENT_EXISTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:C`) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "lz" (MP_TAC o SPECL [`chi:B->C`; `y:C`]) THEN
  ASM_REWRITE_TAC[IN_PADIC_TAME_KUMMER_LEVEL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
  DISCH_THEN(fun raw ->
    MP_TAC(ISPECL (ptc_ctx @ [`e1:num`; `z0:C`; `a:C`])
      (PTF PADIC_TAME_TOP_UNITS_PTH_POWERS)) THEN
    ASM_REWRITE_TAC[raw]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul c y1 b IN ring_carrier c /\
    padic_tame_fixed (p,c,h,g) z0 (ring_mul c y1 b) /\
    ring_pow c (ring_mul c y1 b) p:C = ring_pow c y p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; PADIC_TAME_FIXED_CLAUSES; RING_MUL_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && free_in `a:C` (rand(concl th)) &&
    free_in `y:C` (lhand(concl th)))) THEN
  ABBREV_TAC `w:C = ring_mul c y1 b` THEN
  SUBGOAL_THEN `~(w:C = ring_0 c)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `w:C`; `p:num`] FIELD_POW_EQ_0) THEN
    MP_TAC(ISPECL [`c:C ring`; `y:C`; `p:num`] FIELD_POW_EQ_0) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `padic_tame_fixed (p,c,h,g) z0 (ring_mul c y (ring_inv c w):C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[PADIC_TAME_FIXED] THEN X_GEN_TAC `u:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(PTF PADIC_TAME_PTH_ROOTS_OF_UNITY) THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `(p - 1) * e1`; `z0:C`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW; GSYM RING_INV_POW] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`z0:C`; `M:B group#(K->B->B)`; `z:(C->C)->B`; `chi:B->C`; `y:C`;
     `t:C->C`]) (PTF PADIC_TAME_KUMMER_ELEMENT_FIXED)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `y:C = ring_mul c (ring_mul c y (ring_inv c w)) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(prove
     (`!f y w:A. field f /\ y IN ring_carrier f /\ w IN ring_carrier f /\
                 ~(w = ring_0 f)
                 ==> y = ring_mul f (ring_mul f y (ring_inv f w)) w`,
      FIELD_TAC)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[PADIC_TAME_FIXED_CLAUSES; RING_MUL; RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint module ad V = Hom(V,V) of the plane V = k^2 with its action:  *)
(* a discrete module of dimension 4, killed by p, on which the tame group    *)
(* acts trivially when it does on V.                                         *)
(* ------------------------------------------------------------------------- *)

let PADIC_PLANE_ADJOINT_MODULE = prove
 (`!p (c:C ring) h g e z0 (k:K ring) act.
        padic_tame_context (p,c,h,g) e z0 /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST(free_module k {i:num | i < 2}))
               ==> act t x = x)
        ==> discrete_group_module k (galois_group(padic_number_field p,c) h)
              (krull_topology(padic_number_field p,c) h)
              (hom_module k (free_module k {i:num | i < 2},
                             free_module k {i:num | i < 2}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < 2}) act act) /\
            group_module k (galois_group(padic_number_field p,c) h)
              (hom_module k (free_module k {i:num | i < 2},
                             free_module k {i:num | i < 2}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < 2}) act act) /\
            finitely_generated_module k
              (hom_module k (free_module k {i:num | i < 2},
                             free_module k {i:num | i < 2})) /\
            module_dimension k
              (hom_module k (free_module k {i:num | i < 2},
                             free_module k {i:num | i < 2})) = 4 /\
            (!x. x IN group_carrier(FST(hom_module k
                        (free_module k {i:num | i < 2},
                         free_module k {i:num | i < 2})))
                 ==> group_pow (FST(hom_module k
                        (free_module k {i:num | i < 2},
                         free_module k {i:num | i < 2}))) x p =
                     group_id(FST(hom_module k
                        (free_module k {i:num | i < 2},
                         free_module k {i:num | i < 2})))) /\
            (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
                   x IN group_carrier(FST(hom_module k
                        (free_module k {i:num | i < 2},
                         free_module k {i:num | i < 2})))
                   ==> hom_module_action
                        (galois_group(padic_number_field p,c) h)
                        (free_module k {i:num | i < 2}) act act t x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `W = free_module (k:K ring) {i:num | i < 2}` THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(W:(num->K)group#(K->(num->K)->num->K))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC FINITE_FREE_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (galois_group(padic_number_field p,(c:C ring)) h)
      (W:(num->K)group#(K->(num->K)->num->K)) act`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `discrete_group_module k (galois_group(padic_number_field p,(c:C ring)) h)
        (krull_topology(padic_number_field p,c) h)
        (W:(num->K)group#(K->(num->K)->num->K)) act` THEN
    SIMP_TAC[discrete_group_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
    `krull_topology(padic_number_field p,(c:C ring)) h`;
    `W:(num->K)group#(K->(num->K)->num->K)`;
    `act:(C->C)->(num->K)->num->K`] DISCRETE_GROUP_MODULE_ADJOINT) THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `{i:num | i < 2}`]
    MODULE_DIMENSION_HOM_MODULE_FREE_MODULE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `p:num`)) THEN
    MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `k:K ring`; `W:(num->K)group#(K->(num->K)->num->K)`;
       `act:(C->C)->(num->K)->num->K`; `t:C->C`;
       `x:(num->K)->num->K`]) (PTF HOM_MODULE_ACTION_TAME_GROUP_TRIVIAL)) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_TAME_TOP_SPLIT = prove
 (`!p. prime p
       ==> (p - 1) * (p + 1) = p EXP 2 - 1 /\ p * (p + 1) = p EXP 2 + p /\
           ~(p divides (p + 1))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `?q. p = q + 1` (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `p - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB; EXP_2] THEN ARITH_TAC;
    REWRITE_TAC[EXP_2] THEN ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p:num`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1]]);;

let PADIC_TAME_KUMMER_COCYCLES_TOP = prove
 (`!p (c:C ring) h g (k:K ring) act z0.
 prime p /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\ ~(p = 2) /\
 z0 IN ring_carrier c /\ ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
 field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
 discrete_group_module k (galois_group(padic_number_field p,c) h)
   (krull_topology(padic_number_field p,c) h) (free_module k {i:num | i < 2})
   act /\
 (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 /\
        x IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> act t x = x)
 ==> (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + p) (hom_module k
   (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
   (hom_module_action (galois_group(padic_number_field p,c) h) (free_module k
   {i:num | i < 2}) act act)) SUBSET
     {z | z IN (continuous_crossed_homomorphisms
       (galois_group(padic_number_field p,c) h)
       (krull_topology(padic_number_field p,c) h) (hom_module k (free_module k
       {i:num | i < 2},free_module k {i:num | i < 2})) (hom_module_action
       (galois_group(padic_number_field p,c) h) (free_module k {i:num | i <
       2}) act act)) /\
      !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 ==> z t = group_id(FST
         (hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})))}`,
  REPEAT GEN_TAC THEN PADIC_TAME_FOLD_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `padic_tame_context (p,(c:C ring),h,g) (p EXP 2 - 1) z0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[padic_tame_context] THEN
    ASM_SIMP_TAC[PRIME_TAME_LEVEL_ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `k:K ring`; `act:(C->C)->(num->K)->num->K`])
    PADIC_PLANE_ADJOINT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_TOP_SPLIT) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN DISCH_TAC THEN CONJ_TAC THENL
   [PADIC_TAME_COCYCLES_TAC THEN SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  MATCH_MP_TAC PADIC_TAME_KUMMER_COCYCLES_TOP_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `p + 1`; `z0:C`; `k:K ring`;
    `hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
       (free_module (k:K ring) {i:num | i < 2}) act act`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The leading coefficient. u is a leading coefficient at the level l of the *)
(* cocycle z and the character chi when a Kummer element y of (z,chi) has    *)
(* y^p = 1 + u z0^l modulo terms of absolute value less than |z0|^l          *)
(* (padic_tame_kummer_coefficient). A cocycle of level l has one for every   *)
(* character; for l prime to p and at most p e/(p - 1) it is unique modulo   *)
(* the maximal ideal; it is additive in the character and in the cocycle;    *)
(* an inertia element sg with sg z0 = a z0 multiplies it by a^l and replaces *)
(* the character by its conjugate, a Frobenius that fixes z0 raises it to    *)
(* the p-th power; and when it is not a unit, the p-th powers of the Kummer  *)
(* elements of (z,chi) lie in the level set of l + 1.                        *)
(* ------------------------------------------------------------------------- *)

let padic_tame_kummer_coefficient = new_definition
 `padic_tame_kummer_coefficient
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) (l:num) (z:(C->C)->B) (chi:B->C) (u:C) <=>
        u IN ring_carrier c /\ g u <= &1 /\
        ?y. padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
            g(ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                         (ring_mul c u (ring_pow c z0 l))) < g z0 pow l`;;

(* The product of 1 + u w + r and 1 + u' w + r' is 1 + (u + u') w modulo     *)
(* terms smaller than w, when r and r' are smaller than w and |w| < 1.       *)

let ULTRAMETRIC_LEADING_MUL =
  let RTAC =
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th))))) THEN
    MAP_EVERY UNDISCH_TAC
     [`(w:A) IN ring_carrier c`; `(x:A) IN ring_carrier c`;
      `(x':A) IN ring_carrier c`; `(u:A) IN ring_carrier c`;
      `(u':A) IN ring_carrier c`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC in
  prove
 (`!(c:A ring) g w x x' u u' r r'.
        nonarchimedean_absolute_value c g /\ ~(ring_1 c = ring_0 c) /\
        w IN ring_carrier c /\ x IN ring_carrier c /\ x' IN ring_carrier c /\
        u IN ring_carrier c /\ u' IN ring_carrier c /\
        ring_sub c (ring_sub c x (ring_1 c)) (ring_mul c u w) = r /\
        ring_sub c (ring_sub c x' (ring_1 c)) (ring_mul c u' w) = r' /\
        g w < &1 /\ g u <= &1 /\ g u' <= &1 /\ g r < g w /\ g r' < g w
        ==> g(ring_sub c (ring_sub c (ring_mul c x x') (ring_1 c))
                         (ring_mul c (ring_add c u u') w)) < g w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `(r:A) IN ring_carrier c /\ (r':A) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th))))) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`] ABSOLUTE_VALUE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MAP_EVERY (fun t -> MP_TAC(SPEC t th))
     [`r:A`; `r':A`; `w:A`; `u:A`; `u':A`; `ring_mul c u w:A`;
      `ring_sub c x' (ring_1 c):A`]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->real)(ring_mul c u' w) <= g w /\
                (g:A->real)(ring_mul c u w) <= g w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->real)(ring_sub c x' (ring_1 c)) <= g w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub c x' (ring_1 c):A = ring_add c r' (ring_mul c u' w)`
    SUBST1_TAC THENL [RTAC; ALL_TAC] THEN
    MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN
    ASM_SIMP_TAC[RING_MUL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->real) x' <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `x':A = ring_add c (ring_sub c x' (ring_1 c)) (ring_1 c)`
    SUBST1_TAC THENL [RTAC; ALL_TAC] THEN
    MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; ABSOLUTE_VALUE_1; REAL_LE_REFL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c (ring_sub c (ring_mul c x x') (ring_1 c))
               (ring_mul c (ring_add c u u') w):A =
    ring_add c (ring_mul c r x')
     (ring_add c (ring_mul c (ring_mul c u w) (ring_sub c x' (ring_1 c)))
                 r')`
  SUBST1_TAC THENL [RTAC; ALL_TAC] THEN
  MATCH_MP_TAC ULTRAMETRIC_ADD_LT THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_ADD] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    TRANS_TAC REAL_LET_TRANS `(g:A->real) r * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_RID]];
    MATCH_MP_TAC ULTRAMETRIC_ADD_LT THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; ABSOLUTE_VALUE_MUL] THEN
    TRANS_TAC REAL_LET_TRANS `(g:A->real) w * g w` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* An element x = 1 + u w + r with r smaller than w, |w| < 1, is a unit      *)
(* congruent to 1 modulo w.                                                  *)

let ULTRAMETRIC_LEADING_UNIT = prove
 (`!(c:A ring) g w x u r.
        field c /\ nonarchimedean_absolute_value c g /\
        w IN ring_carrier c /\ x IN ring_carrier c /\ u IN ring_carrier c /\
        ring_sub c (ring_sub c x (ring_1 c)) (ring_mul c u w) = r /\
        g w < &1 /\ g u <= &1 /\ g r < g w
        ==> g(ring_sub c x (ring_1 c)) <= g w /\ g x = &1 /\
            ~(x = ring_0 c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `(r:A) IN ring_carrier c` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)))) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (g:A->real) r /\ &0 <= g u /\ &0 <= g w`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub c x (ring_1 c):A = ring_add c r (ring_mul c u w)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(rand(concl th)))) THEN
      MAP_EVERY UNDISCH_TAC
       [`(w:A) IN ring_carrier c`; `(x:A) IN ring_carrier c`;
        `(u:A) IN ring_carrier c`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN
    ASM_SIMP_TAC[RING_MUL; REAL_LT_IMP_LE; ABSOLUTE_VALUE_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_NEAR_ONE THEN
    EXISTS_TAC `c:A ring` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(g:A->real)(ring_0 c) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC]);;

(* For two such elements x, x' the quotient x'/x is congruent to 1 modulo w; *)
(* if it is congruent to 1 modulo terms smaller than w, then u and u' are    *)
(* congruent.                                                                *)

let ULTRAMETRIC_LEADING_QUOTIENT = prove
 (`!(c:A ring) g w x x' u u' r r'.
        field c /\ nonarchimedean_absolute_value c g /\
        w IN ring_carrier c /\ x IN ring_carrier c /\ x' IN ring_carrier c /\
        u IN ring_carrier c /\ u' IN ring_carrier c /\
        ring_sub c (ring_sub c x (ring_1 c)) (ring_mul c u w) = r /\
        ring_sub c (ring_sub c x' (ring_1 c)) (ring_mul c u' w) = r' /\
        g w < &1 /\ g u <= &1 /\ g u' <= &1 /\ g r < g w /\ g r' < g w
        ==> g(ring_sub c (ring_div c x' x) (ring_1 c)) <= g w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `w:A`; `x:A`; `u:A`; `r:A`]
    ULTRAMETRIC_LEADING_UNIT) THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `w:A`; `x':A`; `u':A`; `r':A`]
    ULTRAMETRIC_LEADING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub c (ring_div c x' x) (ring_1 c):A =
    ring_mul c (ring_sub c (ring_sub c x' (ring_1 c))
                           (ring_sub c x (ring_1 c)))
               (ring_inv c x)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(x:A = ring_0 c)`; `(x:A) IN ring_carrier c`;
      `(x':A) IN ring_carrier c`; `field(c:A ring)`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN FIELD_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_SUB; RING_1;
               RING_INV; REAL_INV_1; REAL_MUL_RID] THEN
  MATCH_MP_TAC ULTRAMETRIC_SUB_LE THEN
  ASM_SIMP_TAC[RING_SUB; RING_1]);;

let ULTRAMETRIC_LEADING_UNIQUE = prove
 (`!(c:A ring) g w x x' u u' r r'.
        field c /\ nonarchimedean_absolute_value c g /\
        w IN ring_carrier c /\ x IN ring_carrier c /\ x' IN ring_carrier c /\
        u IN ring_carrier c /\ u' IN ring_carrier c /\
        ring_sub c (ring_sub c x (ring_1 c)) (ring_mul c u w) = r /\
        ring_sub c (ring_sub c x' (ring_1 c)) (ring_mul c u' w) = r' /\
        g w < &1 /\ g u <= &1 /\ g r < g w /\ g r' < g w /\
        g(ring_sub c (ring_div c x' x) (ring_1 c)) < g w
        ==> g(ring_sub c u u') < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `w:A`; `x:A`; `u:A`; `r:A`]
    ULTRAMETRIC_LEADING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r:A) IN ring_carrier c /\ (r':A) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th))))) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC `d:A = ring_sub c (ring_div c x' x) (ring_1 c)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier c` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `d:A`)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_DIV; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->real)(ring_mul c (ring_sub c u u') w) < g w`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_mul c (ring_sub c u u') w:A =
      ring_sub c (ring_sub c r' r) (ring_mul c d x)`
    SUBST1_TAC THENL
     [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(rand(concl th))))) THEN
      MAP_EVERY UNDISCH_TAC
       [`~(x:A = ring_0 c)`; `(w:A) IN ring_carrier c`;
        `(x:A) IN ring_carrier c`; `(x':A) IN ring_carrier c`;
        `(u:A) IN ring_carrier c`; `(u':A) IN ring_carrier c`;
        `field(c:A ring)`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN FIELD_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ULTRAMETRIC_SUB_LT THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; ABSOLUTE_VALUE_MUL; REAL_MUL_RID] THEN
    MATCH_MP_TAC ULTRAMETRIC_SUB_LT THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 < (g:A->real) w` MP_TAC THENL
     [MP_TAC(ISPECL [`c:A ring`; `g:A->real`; `r:A`] ABSOLUTE_VALUE_POS) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[REAL_LT_RMUL_EQ]]]);;

(* The Kummer elements and the leading coefficients of (z,chi) depend only   *)
(* on the values of chi on the module.                                       *)

let PADIC_TAME_KUMMER_ELEMENT_EQ = prove
 (`!p (c:C ring) h g z0 (M:B group#(K->B->B)) z chi chi' y.
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        (!m. m IN group_carrier(FST M) ==> chi m = chi' m) /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y
        ==> padic_tame_kummer_element (p,c,h,g) z0 z chi' y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2
   (LABEL_TAC "eq") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ke"))))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  REMOVE_THEN "ke" (MP_TAC o SPEC `t:C->C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "eq" MATCH_MP_TAC THEN REMOVE_THEN "zc" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let PADIC_TAME_KUMMER_COEFFICIENT_EQ = prove
 (`!p (c:C ring) h g z0 l (M:B group#(K->B->B)) z chi chi' u.
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        (!m. m IN group_carrier(FST M) ==> chi m = chi' m) /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u
        ==> padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi' u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PADIC_TAME_KUMMER_ELEMENT_EQ THEN
  MAP_EVERY EXISTS_TAC [`M:B group#(K->B->B)`; `chi:B->C`] THEN
  ASM_REWRITE_TAC[]);;

(* A cocycle of level l has a leading coefficient for every character.       *)

let PADIC_TAME_KUMMER_COEFFICIENT_EXISTS = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) ac z chi.
        padic_tame_context (p,c,h,g) e z0 /\ (p - 1) divides e /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        group_homomorphism(FST M,unit_group c) chi
        ==> ?u. padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  SUBGOAL_THEN
   `(z:(C->C)->B) IN continuous_crossed_homomorphisms
      (galois_group(padic_number_field p,c) h)
      (krull_topology(padic_number_field p,c) h)
      (M:B group#(K->B->B)) ac`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN
      padic_tame_kummer_cocycles (p,c,h,g) z0 l (M:B group#(K->B->B)) ac` THEN
    SIMP_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `z:(C->C)->B`; `chi:B->C`]) (PTF PADIC_TAME_KUMMER_ELEMENT_EXISTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y0:C`) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`z0:C`; `l:num`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `z:(C->C)->B`; `chi:B->C`; `y0:C`])
    (PTF PADIC_TAME_KUMMER_COCYCLES_NORMALIZED)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`z0:C`; `z:(C->C)->B`; `chi:B->C`; `ring_mul c y0 b:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `y:C = ring_mul c y0 b` THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `ring_sub c (ring_pow c y p) (ring_1 c):C`; `l:num`])
    PADIC_TAME_LEVEL_FACTOR) THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1; PADIC_TAME_FIXED_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:C` THEN ASM_REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  EXISTS_TAC `y:C` THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_POW; ABSOLUTE_VALUE_0;
               REAL_POW_LT]);;

(* The powers of z0: the facts used with every level.                        *)

let PADIC_TAME_UNIFORMIZER_POW = prove
 (`!p (c:C ring) h g e z0 l.
        padic_tame_context (p,c,h,g) e z0
        ==> ring_pow c z0 l IN ring_carrier c /\
            g(ring_pow c z0 l) = g z0 pow l /\ &0 < g z0 pow l /\
            g z0 pow l <= &1 /\ (~(l = 0) ==> g z0 pow l < &1) /\
            g z0 pow (l + 1) < g z0 pow l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_POW_LT; REAL_POW_1_LE;
               REAL_LT_IMP_LE] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    TRANS_TAC REAL_LET_TRANS `(g:C->real) z0 pow 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_POW_1]];
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT]]);;

(* For a level l prime to p and at most p e/(p - 1) two leading coefficients *)
(* of the same cocycle and character are congruent.                          *)

let PADIC_TAME_KUMMER_COEFFICIENT_UNIQUE = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) z chi u u'.
        padic_tame_context (p,c,h,g) e z0 /\
        ~(p divides l) /\ (p - 1) * l <= p * e /\
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u'
        ==> g(ring_sub c u u') < &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `z:(C->C)->B`; `chi:B->C`; t])
      PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) [`y:C`; `y':C`] THEN
  SUBGOAL_THEN
   `ring_div c y' y IN ring_carrier c /\
    padic_tame_fixed (p,c,h,g) z0 (ring_div c y' y:C) /\
    ring_pow c (ring_div c y' y) p:C =
    ring_div c (ring_pow c y' p) (ring_pow c y p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN CONJ_TAC THENL
     [REWRITE_TAC[PADIC_TAME_FIXED] THEN X_GEN_TAC `t:C->C` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`z0:C`; `M:B group#(K->B->B)`; `z:(C->C)->B`; `chi:B->C`; `y:C`;
         `y':C`; `t:C->C`]) (PTF PADIC_TAME_KUMMER_ELEMENT_UNIQUE)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; RING_INV_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c (ring_div c (ring_pow c y' p) (ring_pow c y p))
                          (ring_1 c)) <= g(ring_pow c z0 l)`
  MP_TAC THENL
   [MATCH_MP_TAC ULTRAMETRIC_LEADING_QUOTIENT THEN
    MAP_EVERY EXISTS_TAC
     [`u:C`; `u':C`;
      `ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                  (ring_mul c u (ring_pow c z0 l)):C`;
      `ring_sub c (ring_sub c (ring_pow c y' p) (ring_1 c))
                  (ring_mul c u' (ring_pow c z0 l)):C`] THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`; `ring_div c y' y:C`])
    PADIC_TAME_LEVEL_PTH_POWER_STEP_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC ULTRAMETRIC_LEADING_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow c z0 l:C`; `ring_pow c y p:C`; `ring_pow c y' p:C`;
    `ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                (ring_mul c u (ring_pow c z0 l)):C`;
    `ring_sub c (ring_sub c (ring_pow c y' p) (ring_1 c))
                (ring_mul c u' (ring_pow c z0 l)):C`] THEN
  ASM_SIMP_TAC[RING_POW] THEN ASM_REAL_ARITH_TAC);;

(* The leading coefficient is additive in the character: products of         *)
(* characters, the trivial character, powers.                                *)

let PADIC_TAME_KUMMER_COEFFICIENT_MUL = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) z chi chi' u u'.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        group_homomorphism(FST M,unit_group c) chi' /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi' u'
        ==> padic_tame_kummer_coefficient (p,c,h,g) z0 l z
              (\m. ring_mul c (chi m) (chi' m)) (ring_add c u u')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (t,x) ->
    MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `z:(C->C)->B`; x; t])
      PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`y:C`,`chi:B->C`; `y':C`,`chi':B->C`] THEN
  EXISTS_TAC `ring_mul c y y':C` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `M:B group#(K->B->B)`; `z:(C->C)->B`; `chi:B->C`;
       `chi':B->C`; `y:C`; `y':C`]) PADIC_TAME_KUMMER_ELEMENT_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
    check (fun th ->
      is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow l`)) THEN
  MATCH_MP_TAC ULTRAMETRIC_LEADING_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                (ring_mul c u (ring_pow c z0 l)):C`;
    `ring_sub c (ring_sub c (ring_pow c y' p) (ring_1 c))
                (ring_mul c u' (ring_pow c z0 l)):C`] THEN
  ASM_SIMP_TAC[RING_POW]);;

let PADIC_TAME_KUMMER_COEFFICIENT_ONE = prove
 (`!p (c:C ring) h g e z0 l (z:(C->C)->B).
        padic_tame_context (p,c,h,g) e z0
        ==> padic_tame_kummer_coefficient (p,c,h,g) z0 l z
              (\m. ring_1 c) (ring_0 c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_POS] THEN
  EXISTS_TAC `ring_1 c:C` THEN
  ASM_SIMP_TAC[RING_POW_ONE; RING_SUB_REFL; RING_1; RING_MUL_LZERO; RING_POW;
               RING_SUB_RZERO; RING_0; ABSOLUTE_VALUE_0; REAL_POW_LT] THEN
  ASM_REWRITE_TAC[padic_tame_kummer_element; RING_1] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  SIMP_TAC[RING_MUL_LID; RING_1]);;

let PADIC_TAME_KUMMER_COEFFICIENT_POW = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) z chi u.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u
        ==> !n. padic_tame_kummer_coefficient (p,c,h,g) z0 l z
                  (\m. ring_pow c (chi m) n)
                  (ring_mul c (ring_of_num c n) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier c` ASSUME_TAC THENL
   [UNDISCH_TAC
     `padic_tame_kummer_coefficient (p,c,h,g) z0 l
        (z:(C->C)->B) chi (u:C)` THEN
    SIMP_TAC[padic_tame_kummer_coefficient];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_OF_NUM_0; RING_MUL_LZERO] THEN
    MATCH_MP_TAC PADIC_TAME_KUMMER_COEFFICIENT_ONE THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_of_num c (SUC n)) u:C =
    ring_add c u (ring_mul c (ring_of_num c n) u)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_of_num] THEN
    MP_TAC(ISPECL [`c:C ring`; `n:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num (c:C ring) n`,`v:C`) THEN
    UNDISCH_TAC `(u:C) IN ring_carrier c` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN GEN_TAC THEN
    POP_ASSUM MP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `chi:B->C`; `\m:B. ring_pow c ((chi:B->C) m) n`; `u:C`;
     `ring_mul c (ring_of_num c n) u:C`])
    PADIC_TAME_KUMMER_COEFFICIENT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(\m:B. ring_pow c ((chi:B->C) m) n) =
    (\x. group_pow (unit_group c) x n) o chi`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; UNIT_GROUP_POW]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(c:C ring)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP]);;

(* The p-th power of a Kummer element is fixed by the tame group and is      *)
(* congruent to 1 modulo z0^l when the pair has a leading coefficient.       *)

let PADIC_TAME_KUMMER_COEFFICIENT_POWER = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) z chi u y.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        u IN ring_carrier c /\ g u <= &1 /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y /\
        g(ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                     (ring_mul c u (ring_pow c z0 l))) < g z0 pow l
        ==> y IN ring_carrier c /\ ~(y = ring_0 c) /\
            ring_pow c y p IN ring_carrier c /\
            padic_tame_fixed (p,c,h,g) z0 (ring_pow c y p) /\
            g(ring_sub c (ring_pow c y p) (ring_1 c)) <= g z0 pow l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[PADIC_TAME_FIXED] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `M:B group#(K->B->B)`; `z:(C->C)->B`; `chi:B->C`; `y:C`;
       `t:C->C`]) (PTF PADIC_TAME_KUMMER_ELEMENT_POW_FIXED)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`; `ring_pow c z0 l:C`; `ring_pow c y p:C`; `u:C`;
    `ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                (ring_mul c u (ring_pow c z0 l)):C`]
    ULTRAMETRIC_LEADING_UNIT) THEN
  ASM_SIMP_TAC[RING_POW]);;

(* The inertia group on the leading coefficient: for sg in the inertia group *)
(* with sg z0 = a z0 the conjugate character has the coefficient a^l u.      *)

let PADIC_TAME_KUMMER_COEFFICIENT_INERTIA = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi sg a u.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        z IN crossed_homomorphisms
               (galois_group(padic_number_field p,c) h) M ac /\
        group_homomorphism(FST M,unit_group c) chi /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u
        ==> padic_tame_kummer_coefficient (p,c,h,g) z0 l z
              (\m. sg(chi(ac
                 (group_inv (galois_group(padic_number_field p,c) h) sg)
                 m)))
              (ring_mul c (ring_pow c a l) u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:C->C) IN padic_inertia_group (p,c,h,g)` THEN
    SIMP_TAC[IN_PADIC_INERTIA_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`])
    PADIC_TAME_CONTEXT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 2]) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`; `a:C`])
    PADIC_TAME_CHARACTER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (z:(C->C)->B) s IN group_carrier(FST(M:B group#(K->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (M:B group#(K->B->B)) ac` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `chi:B->C`; `u:C`; `y:C`]) PADIC_TAME_KUMMER_COEFFICIENT_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x:C = ring_pow c y p` THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `sg:C->C`; `a:C`; `x:C`])
    PADIC_TAME_LEVEL_INERTIA_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW;
               REAL_POW_ONE; REAL_MUL_LID] THEN
  EXISTS_TAC `(sg:C->C) y` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL (ptc_ctx @
      [`e:num`; `z0:C`; `k:K ring`; `M:B group#(K->B->B)`;
       `ac:(C->C)->B->B`; `z:(C->C)->B`; `chi:B->C`; `y:C`; `sg:C->C`])
      (PTF PADIC_TAME_KUMMER_ELEMENT_GALOIS)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
  SUBGOAL_THEN
   `ring_sub c (ring_sub c ((sg:C->C) x) (ring_1 c))
               (ring_mul c (ring_mul c (ring_pow c a l) u)
                           (ring_pow c z0 l)) =
    ring_add c
     (ring_sub c (ring_sub c (sg x) (ring_1 c))
                 (ring_mul c (ring_pow c a l) (ring_sub c x (ring_1 c))))
     (ring_mul c (ring_pow c a l)
        (ring_sub c (ring_sub c x (ring_1 c))
                    (ring_mul c u (ring_pow c z0 l))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r v a u w x:A.
        v IN ring_carrier r /\ a IN ring_carrier r /\ u IN ring_carrier r /\
        w IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_sub r (ring_sub r v (ring_1 r))
                       (ring_mul r (ring_mul r a u) w) =
            ring_add r
             (ring_sub r (ring_sub r v (ring_1 r))
                         (ring_mul r a (ring_sub r x (ring_1 r))))
             (ring_mul r a
                (ring_sub r (ring_sub r x (ring_1 r)) (ring_mul r u w)))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC ULTRAMETRIC_ADD_LT THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_1; ABSOLUTE_VALUE_MUL;
               ABSOLUTE_VALUE_POW; REAL_POW_ONE; REAL_MUL_LID] THEN
  ASM_REAL_ARITH_TAC);;

(* A Frobenius that fixes z0 on the leading coefficient: the conjugate       *)
(* character has the coefficient u^p.                                        *)

let PADIC_TAME_KUMMER_COEFFICIENT_FROBENIUS = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi fr u.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        z IN crossed_homomorphisms
               (galois_group(padic_number_field p,c) h) M ac /\
        group_homomorphism(FST M,unit_group c) chi /\
        fr IN group_carrier(galois_group(padic_number_field p,c) h) /\
        fr z0 = z0 /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (fr y) (ring_pow c y p)) < &1) /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u
        ==> padic_tame_kummer_coefficient (p,c,h,g) z0 l z
              (\m. fr(chi(ac
                 (group_inv (galois_group(padic_number_field p,c) h) fr)
                 m)))
              (ring_pow c u p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `fr:C->C`])
    PADIC_TAME_CONTEXT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 2]) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (z:(C->C)->B) s IN group_carrier(FST(M:B group#(K->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (M:B group#(K->B->B)) ac` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `chi:B->C`; `u:C`; `y:C`]) PADIC_TAME_KUMMER_COEFFICIENT_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x:C = ring_pow c y p` THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`; `fr:C->C`; `x:C`])
    PADIC_TAME_LEVEL_FROBENIUS_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(fr:C->C) x IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ SUC(p - 1) = p /\ l + l * (p - 1) = l * p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    SPEC_TAC(`p:num`,`q:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[SUC_SUB1; MULT_CLAUSES; NOT_SUC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_POW_1_LE;
               ABSOLUTE_VALUE_POS] THEN
  EXISTS_TAC `(fr:C->C) y` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL (ptc_ctx @
      [`e:num`; `z0:C`; `k:K ring`; `M:B group#(K->B->B)`;
       `ac:(C->C)->B->B`; `z:(C->C)->B`; `chi:B->C`; `y:C`; `fr:C->C`])
      (PTF PADIC_TAME_KUMMER_ELEMENT_GALOIS)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
  ABBREV_TAC
   `d:C = ring_sub c (ring_sub c ((fr:C->C) x) (ring_1 c))
                     (ring_mul c (ring_pow c u p) (ring_pow c z0 l))` THEN
  ABBREV_TAC `q:C = ring_pow c z0 (l * (p - 1))` THEN
  SUBGOAL_THEN
   `(d:C) IN ring_carrier c /\ (q:C) IN ring_carrier c /\
    (g:C->real) q = g z0 pow (l * (p - 1)) /\ &0 < g q`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "q"] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
             MATCH_MP_TAC RING_POW ORELSE CONJ_TAC) THEN
      REWRITE_TAC[RING_1] THEN
      TRY(FIRST_ASSUM MATCH_MP_TAC) THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN
       `(g:C->real)(ring_pow c z0 (l * (p - 1))) = g z0 pow (l * (p - 1))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC REAL_POW_LT THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_mul c d q) < g z0 pow l * g q` MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_LT_RMUL_EQ; REAL_POW_LT]] THEN
  SUBGOAL_THEN
   `ring_mul c d q:C =
    ring_add c
     (ring_sub c (ring_mul c (ring_sub c ((fr:C->C) x) (ring_1 c)) q)
                 (ring_pow c (ring_sub c x (ring_1 c)) p))
     (ring_sub c (ring_pow c (ring_sub c x (ring_1 c)) p)
                 (ring_pow c (ring_mul c u (ring_pow c z0 l)) p))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_pow c (ring_mul c u (ring_pow c z0 l)) p:C =
      ring_mul c (ring_pow c u p) (ring_mul c (ring_pow c z0 l) q)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `q:C`)) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW;
                   GSYM RING_POW_ADD];
      ALL_TAC] THEN
    EXPAND_TAC "d" THEN
    MATCH_MP_TAC(RING_RULE
     `!r v w z q a:A.
        v IN ring_carrier r /\ w IN ring_carrier r /\ z IN ring_carrier r /\
        q IN ring_carrier r /\ a IN ring_carrier r
        ==> ring_mul r (ring_sub r (ring_sub r v (ring_1 r))
                                   (ring_mul r w z)) q =
            ring_add r
             (ring_sub r (ring_mul r (ring_sub r v (ring_1 r)) q) a)
             (ring_sub r a (ring_mul r w (ring_mul r z q)))`) THEN
    REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
           MATCH_MP_TAC RING_POW ORELSE CONJ_TAC) THEN
    REWRITE_TAC[RING_1] THEN
    TRY(FIRST_ASSUM MATCH_MP_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z0 pow l * g(q:C) = g z0 pow (l * p)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_POW_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC ULTRAMETRIC_ADD_LT THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_1] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `(g:C->real) z0 pow (l * p + 1)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`; `ring_sub c x (ring_1 c):C`;
    `ring_mul c u (ring_pow c z0 l):C`; `(g:C->real) z0 pow l`]
    ULTRAMETRIC_POW_SUB_LE) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_1; ABSOLUTE_VALUE_MUL] THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p - 1`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) < c ==> a <= b ==> a < c`) THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  SUBGOAL_THEN
   `((g:C->real) z0 pow l) pow p =
    g z0 pow l * (g z0 pow l) pow (p - 1)`
  SUBST1_TAC THENL
   [FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `SUC(p - 1)`)) THEN
    REWRITE_TAC[real_pow];
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_SIMP_TAC[REAL_POW_LT]]);;

(* When the leading coefficient is not a unit, the p-th powers of the Kummer *)
(* elements of the pair lie in the level set of l + 1.                       *)

let PADIC_TAME_KUMMER_COEFFICIENT_SMALL = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) z chi u y.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u /\ g u < &1 /\
        padic_tame_kummer_element (p,c,h,g) z0 z chi y
        ==> ring_pow c y p IN padic_tame_kummer_level (p,c,h,g) z0 (l + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `chi:B->C`; `u:C`; `y':C`]) PADIC_TAME_KUMMER_COEFFICIENT_POWER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `z:(C->C)->B`; `chi:B->C`; `y:C`])
    PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x:C = ring_pow c y' p` THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_sub c x (ring_1 c)) <= g z0 pow (l + 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PADIC_TAME_VALUE_LT_STEP THEN PADIC_TAME_WITNESS_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; PADIC_TAME_FIXED_CLAUSES] THEN
    SUBGOAL_THEN
     `ring_sub c x (ring_1 c):C =
      ring_add c (ring_sub c (ring_sub c x (ring_1 c))
                             (ring_mul c u (ring_pow c z0 l)))
                 (ring_mul c u (ring_pow c z0 l))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r x v:A. x IN ring_carrier r /\ v IN ring_carrier r
                  ==> ring_sub r x (ring_1 r) =
                      ring_add r (ring_sub r (ring_sub r x (ring_1 r)) v)
                                 v`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC ULTRAMETRIC_ADD_LT THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_1; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div c y y' IN ring_carrier c /\ ~(ring_div c y y':C = ring_0 c) /\
    padic_tame_fixed (p,c,h,g) z0 (ring_div c y y':C) /\
    ring_pow c y p:C = ring_mul c x (ring_pow c (ring_div c y y') p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
      REWRITE_TAC[PADIC_TAME_FIXED] THEN X_GEN_TAC `t:C->C` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`z0:C`; `M:B group#(K->B->B)`; `z:(C->C)->B`; `chi:B->C`; `y':C`;
         `y:C`; `t:C->C`]) (PTF PADIC_TAME_KUMMER_ELEMENT_UNIQUE)) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `x:C`)) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_DIV] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(prove
       (`!f y w:A. field f /\ y IN ring_carrier f /\ w IN ring_carrier f /\
                   ~(w = ring_0 f)
                   ==> y = ring_mul f w (ring_div f y w)`,
        FIELD_TAC)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_PADIC_TAME_KUMMER_LEVEL] THEN
  MAP_EVERY EXISTS_TAC [`x:C`; `ring_div c y y':C`] THEN
  ASM_REWRITE_TAC[]);;

(* The leading coefficient is additive in the cocycle.                       *)

let PADIC_TAME_KUMMER_COEFFICIENT_ADD = prove
 (`!p (c:C ring) h g e z0 l (M:B group#(K->B->B)) z z' chi u u'.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M) /\
                 z' s IN group_carrier(FST M)) /\
        group_homomorphism(FST M,unit_group c) chi /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z' chi u'
        ==> padic_tame_kummer_coefficient (p,c,h,g) z0 l
              (group_mul
                (FST(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M))) z z')
              chi (ring_add c u u')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_tame_kummer_coefficient] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `l:num`])
    PADIC_TAME_UNIFORMIZER_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (t,w) ->
    MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; w; `chi:B->C`; t])
      PADIC_TAME_KUMMER_ELEMENT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`y:C`,`z:(C->C)->B`; `y':C`,`z':(C->C)->B`] THEN
  EXISTS_TAC `ring_mul c y y':C` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `M:B group#(K->B->B)`; `z:(C->C)->B`; `z':(C->C)->B`;
       `chi:B->C`; `y:C`; `y':C`]) PADIC_TAME_KUMMER_ELEMENT_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
    check (fun th ->
      is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow l`)) THEN
  MATCH_MP_TAC ULTRAMETRIC_LEADING_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub c (ring_sub c (ring_pow c y p) (ring_1 c))
                (ring_mul c u (ring_pow c z0 l)):C`;
    `ring_sub c (ring_sub c (ring_pow c y' p) (ring_1 c))
                (ring_mul c u' (ring_pow c z0 l)):C`] THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The pieces without a character. The conjugate of a character chi of ad V  *)
(* by s is chi composed with T_s = det(s) Ad(s^-1): the elements of the      *)
(* Galois group act on the p-th roots of unity through the cyclotomic        *)
(* character, which is the determinant.                                      *)
(* ------------------------------------------------------------------------- *)

let PADIC_PLANE_CONJUGATE_CHARACTER = prove
 (`!p (c:C ring) h g e z0 (k:K ring) (M:B group#(K->B->B)) ac s d chi m.
        padic_tame_context (p,c,h,g) e z0 /\
        field k /\ ring_char k = p /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        d = ring_of_int k (cyclotomic_character c p s) /\
        group_homomorphism(FST M,unit_group c) chi /\
        m IN group_carrier(FST M)
        ==> s(chi(ac (group_inv (galois_group(padic_number_field p,c) h) s)
                     m)) =
            chi(SND M d
                 (ac (group_inv (galois_group(padic_number_field p,c) h) s)
                     m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ABBREV_TAC
   `m':B = (ac:(C->C)->B->B)
             (group_inv (galois_group(padic_number_field p,(c:C ring)) h)
                        (s:C->C)) (m:B)` THEN
  SUBGOAL_THEN `(m':B) IN group_carrier(FST(M:B group#(K->B->B)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "m'" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `padic_number_field p`;
    `c:C ring`; `k:K ring`; `\x:K. ring_1 (c:C ring)`; `p:num`; `s:C->C`]
   GALOIS_ADDITIVE_CHARACTER_ACTION) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_ONE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC PADIC_PRIMITIVE_ROOT_EXISTS THEN
    PADIC_TAME_WITNESS_TAC THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 SUBST1_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`k:K ring`; `FST(M:B group#(K->B->B))`;
                 `SND(M:B group#(K->B->B))`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[REWRITE_RULE[UNIT_GROUP_POW]
     (MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`FST(M:B group#(K->B->B))`; `c:C ring`; `chi:B->C`;
                   `m':B`] GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_POW_EQ_1 THEN
    EXISTS_TAC `FST(M:B group#(K->B->B))` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `p:num`)) THEN
    MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the unit ball that is congruent to its p-th power is        *)
(* congruent to a natural number: the residue field has characteristic p,    *)
(* and the fixed points of its Frobenius are the prime field.                *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIT_BALL_FROBENIUS_FIXED_NUM = prove
 (`!p (c:C ring) h g e z0 y.
        padic_tame_context (p,c,h,g) e z0 /\
        y IN ring_carrier c /\ g y <= &1 /\
        g(ring_sub c (ring_pow c y p) y) < &1
        ==> ?n. g(ring_sub c (ring_of_num c n) y) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
  DISCH_THEN(fun raw ->
    MP_TAC(ISPECL ptc_ctx PADIC_UNIT_BALL_PLACE) THEN REWRITE_TAC[raw]) THEN
  SUBGOAL_THEN
   `(y:C) IN {x | x IN ring_carrier c /\ (g:C->real) x <= &1} /\
    ring_pow c y p IN {x | x IN ring_carrier c /\ g x <= &1} /\
    ring_sub c (ring_pow c y p) y IN {x | x IN ring_carrier c /\ g x < &1}`
  MP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `B = {x:C | x IN ring_carrier c /\ (g:C->real) x <= &1}` THEN
  ABBREV_TAC `mm = {x:C | x IN ring_carrier c /\ (g:C->real) x < &1}` THEN
  STRIP_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4; 5; 6; 9; 10]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  MP_TAC(ISPEC `quotient_ring (subring_generated c (B:C->bool)) mm`
    FROBENIUS_FIXED) THEN
  MP_TAC(ISPEC `quotient_ring (subring_generated c (B:C->bool)) mm`
    PRIME_SUBRING_FINITE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_coset (subring_generated c (B:C->bool)) mm y`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated c (B:C->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    MP_TAC(ISPECL
     [`subring_generated c (B:C->bool)`; `mm:C->bool`;
      `ring_pow c y p:C`; `y:C`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED;
                    RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SYM o CONJUNCT2)) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN DISCH_TAC THEN
  EXISTS_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`subring_generated c (B:C->bool)`; `mm:C->bool`;
    `ring_of_num c n:C`; `y:C`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`subring_generated c (B:C->bool)`; `n:num`]
      RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
    EXPAND_TAC "mm" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra on the plane k^2. For an endomorphism A with trace t and   *)
(* determinant d put B y = t y - A y (the adjugate) and, for an endomorphism *)
(* f, T f = B o f o A. Then T is a root of the cubic                         *)
(* (X - d)(X^2 - (t^2 - 2 d) X + d^2), written here at a vector x without    *)
(* subtractions: T^3 f + d T^2 f + d t^2 T f = t^2 T^2 f + d^2 T f + d^3 f.  *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_ADJUGATE_APPLY = prove
 (`!(k:K ring) A b y.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i:num | i < 2}) A /\
        (!y. y IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> b y =
                 group_div (FST(free_module k {i:num | i < 2}))
                  (SND(free_module k {i:num | i < 2})
                     (module_trace k (free_module k {i:num | i < 2}) A) y)
                  (A y)) /\
        y IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> b y IN group_carrier(FST(free_module k {i:num | i < 2})) /\
            (!j. j < 2
                 ==> b y j =
                     ring_sub k
                      (ring_mul k
                        (module_trace k (free_module k {i:num | i < 2}) A)
                        (y j))
                      (ring_add k
                        (ring_mul k (y 0)
                           (A (free_module_basis k {i:num | i < 2} 0) j))
                        (ring_mul k (y 1)
                           (A (free_module_basis k {i:num | i < 2} 1) j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:(num->K)->num->K`]
    FREE_MODULE_2_TRACE_DET_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(A:(num->K)->num->K) y IN
    group_carrier(FST(free_module k {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FREE_MODULE_2_CLOSED] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A:(num->K)->num->K`; `y:num->K`; `j:num`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `j < 2 ==> j = 0 \/ j = 1`)) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS]);;

(* ------------------------------------------------------------------------- *)
(* The cubic relation on the plane: for an endomorphism A of k^2 with trace  *)
(* t and determinant d, b = t - A its adjugate, and vectors y0, y1 with      *)
(* y2 = t y1 - d y0 and y3 = t y2 - d y1, the vectors b^j y_j satisfy the    *)
(* relation of the polynomial (X - d) (X^2 - (t^2 - 2 d) X + d^2).           *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_ADJUGATE_CUBIC = prove
 (`!(k:K ring) A b y0 y1 y2 y3.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
         (free_module k {i:num | i < 2},free_module k {i:num | i < 2}) A /\
        (!y. y IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> b y =
                 group_div (FST(free_module k {i:num | i < 2}))
                  (SND(free_module k {i:num | i < 2})
                     (module_trace k (free_module k {i:num | i < 2}) A) y)
                  (A y)) /\
        y0 IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        y1 IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        y2 =
        group_div (FST(free_module k {i:num | i < 2}))
         (SND(free_module k {i:num | i < 2})
            (module_trace k (free_module k {i:num | i < 2}) A) y1)
         (SND(free_module k {i:num | i < 2})
            (module_det k (free_module k {i:num | i < 2}) A) y0) /\
        y3 =
        group_div (FST(free_module k {i:num | i < 2}))
         (SND(free_module k {i:num | i < 2})
            (module_trace k (free_module k {i:num | i < 2}) A) y2)
         (SND(free_module k {i:num | i < 2})
            (module_det k (free_module k {i:num | i < 2}) A) y1)
        ==> group_mul (FST(free_module k {i:num | i < 2})) (b(b(b y3)))
             (group_mul (FST(free_module k {i:num | i < 2}))
               (SND(free_module k {i:num | i < 2})
                  (module_det k (free_module k {i:num | i < 2}) A)
                  (b(b y2)))
               (SND(free_module k {i:num | i < 2})
                  (ring_mul k
                    (module_det k (free_module k {i:num | i < 2}) A)
                    (ring_pow k
                      (module_trace k (free_module k {i:num | i < 2}) A) 2))
                  (b y1))) =
            group_mul (FST(free_module k {i:num | i < 2}))
             (SND(free_module k {i:num | i < 2})
                (ring_pow k
                  (module_trace k (free_module k {i:num | i < 2}) A) 2)
                (b(b y2)))
             (group_mul (FST(free_module k {i:num | i < 2}))
               (SND(free_module k {i:num | i < 2})
                  (ring_pow k
                    (module_det k (free_module k {i:num | i < 2}) A) 2)
                  (b y1))
               (SND(free_module k {i:num | i < 2})
                  (ring_pow k
                    (module_det k (free_module k {i:num | i < 2}) A) 3)
                  y0))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y2") (LABEL_TAC "y3")) THEN
  MP_TAC(ISPECL [`k:K ring`; `A:(num->K)->num->K`]
    FREE_MODULE_2_TRACE_DET_IN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(y2:num->K) IN group_carrier(FST(free_module k {i:num | i < 2})) /\
    y2 0 =
    ring_sub k
     (ring_mul k (module_trace k (free_module k {i:num | i < 2}) A) (y1 0))
     (ring_mul k (module_det k (free_module k {i:num | i < 2}) A) (y0 0)) /\
    y2 1 =
    ring_sub k
     (ring_mul k (module_trace k (free_module k {i:num | i < 2}) A) (y1 1))
     (ring_mul k (module_det k (free_module k {i:num | i < 2}) A) (y0 1))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "y2" SUBST1_TAC THEN REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
    REMOVE_THEN "y2" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `(y3:num->K) IN group_carrier(FST(free_module k {i:num | i < 2})) /\
    y3 0 =
    ring_sub k
     (ring_mul k (module_trace k (free_module k {i:num | i < 2}) A) (y2 0))
     (ring_mul k (module_det k (free_module k {i:num | i < 2}) A) (y1 0)) /\
    y3 1 =
    ring_sub k
     (ring_mul k (module_trace k (free_module k {i:num | i < 2}) A) (y2 1))
     (ring_mul k (module_det k (free_module k {i:num | i < 2}) A) (y1 1))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "y3" SUBST1_TAC THEN REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
    REMOVE_THEN "y3" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> (b:(num->K)->num->K) y IN
            group_carrier(FST(free_module k {i:num | i < 2})) /\
            b y 0 =
            ring_sub k
             (ring_mul k
               (module_trace k (free_module k {i:num | i < 2}) A) (y 0))
             (ring_add k
               (ring_mul k (y 0)
                  (A (free_module_basis k {i:num | i < 2} 0) 0))
               (ring_mul k (y 1)
                  (A (free_module_basis k {i:num | i < 2} 1) 0))) /\
            b y 1 =
            ring_sub k
             (ring_mul k
               (module_trace k (free_module k {i:num | i < 2}) A) (y 1))
             (ring_add k
               (ring_mul k (y 0)
                  (A (free_module_basis k {i:num | i < 2} 0) 1))
               (ring_mul k (y 1)
                  (A (free_module_basis k {i:num | i < 2} 1) 1)))`
  (LABEL_TAC "b") THENL
   [X_GEN_TAC `y:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `A:(num->K)->num->K`; `b:(num->K)->num->K`; `y:num->K`]
     FREE_MODULE_2_ADJUGATE_APPLY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th))) THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    USE_THEN "b" (MP_TAC o SPEC t) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
   [`y1:num->K`; `y2:num->K`; `(b:(num->K)->num->K) y2`; `y3:num->K`;
    `(b:(num->K)->num->K) y3`; `(b:(num->K)->num->K) (b y3)`] THEN
  REMOVE_THEN "b" (K ALL_TAC) THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`k:K ring`; `A:(num->K)->num->K`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  MAP_EVERY (fun y ->
    MP_TAC(ISPECL [`k:K ring`; y] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`y0:num->K`; `y1:num->K`] THEN
  SUBGOAL_THEN
   `ring_pow k (module_trace k (free_module k {i:num | i < 2}) A) 2 IN
    ring_carrier (k:K ring) /\
    ring_pow k (module_det k (free_module k {i:num | i < 2}) A) 2 IN
    ring_carrier k /\
    ring_pow k (module_det k (free_module k {i:num | i < 2}) A) 3 IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let l,r = dest_eq w in
    MP_TAC(ISPECL [`k:K ring`; l; r] FREE_MODULE_2_EQ)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  MP_TAC(ISPECL [`k:K ring`; `A:(num->K)->num->K`]
    FREE_MODULE_TRACE_DET_LT_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cubic relation for the map tw = det(s) Ad(s^-1) of the endomorphisms  *)
(* of a plane with an action of a group: tw f = b o f o A with A the action  *)
(* of s and b = det(s) A^-1 its adjugate. The trace n1 and the determinant   *)
(* n2 of s are natural numbers here, so that the relation is one between     *)
(* powers in the additive group of the endomorphisms.                        *)
(* ------------------------------------------------------------------------- *)

let PLANE_ADJOINT_TWIST_CUBIC = prove
 (`!(k:K ring) (G:X group) act s tw n1 n2 f.
        ~(ring_1 k = ring_0 k) /\
        group_module k G (free_module k {i:num | i < 2}) act /\
        s IN group_carrier G /\
        module_trace k (free_module k {i:num | i < 2}) (act s) =
        ring_of_num k n1 /\
        module_det k (free_module k {i:num | i < 2}) (act s) =
        ring_of_num k n2 /\
        (!m. m IN group_carrier(FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
             ==> tw m =
                 SND(hom_module k
                      (free_module k {i:num | i < 2},
                       free_module k {i:num | i < 2}))
                    (ring_of_num k n2)
                    (hom_module_action G (free_module k {i:num | i < 2})
                       act act (group_inv G s) m)) /\
        f IN group_carrier(FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
        ==> tw f IN group_carrier(FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2}))) /\
            group_mul (FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
             (tw(tw(tw f)))
             (group_mul (FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
               (group_pow (FST(hom_module k
                  (free_module k {i:num | i < 2},
                   free_module k {i:num | i < 2})))
                 (tw(tw f)) n2)
               (group_pow (FST(hom_module k
                  (free_module k {i:num | i < 2},
                   free_module k {i:num | i < 2})))
                 (tw f) (n2 * n1 EXP 2))) =
            group_mul (FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
             (group_pow (FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
               (tw(tw f)) (n1 EXP 2))
             (group_mul (FST(hom_module k
                (free_module k {i:num | i < 2},
                 free_module k {i:num | i < 2})))
               (group_pow (FST(hom_module k
                  (free_module k {i:num | i < 2},
                   free_module k {i:num | i < 2})))
                 (tw f) (n2 EXP 2))
               (group_pow (FST(hom_module k
                  (free_module k {i:num | i < 2},
                   free_module k {i:num | i < 2})))
                 f (n2 EXP 3)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "twdef") ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `module_homomorphism k
     (free_module k {i:num | i < 2},free_module k {i:num | i < 2})
     ((act:X->(num->K)->num->K) s)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G (s:X) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:X group`; `free_module (k:K ring) {i:num | i < 2}`;
    `free_module (k:K ring) {i:num | i < 2}`;
    `act:X->(num->K)->num->K`; `act:X->(num->K)->num->K`]
   GROUP_MODULE_HOM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  ABBREV_TAC
   `ad = hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2})` THEN
  ABBREV_TAC
   `Ad = hom_module_action (G:X group)
          (free_module (k:K ring) {i:num | i < 2})
          (act:X->(num->K)->num->K) act` THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                                  (K->((num->K)->num->K)->(num->K)->num->K)))
        ==> m IN EXTENSIONAL
                  (group_carrier(FST(free_module k {i:num | i < 2}))) /\
            module_homomorphism k
             (free_module k {i:num | i < 2},free_module k {i:num | i < 2}) m`
  (LABEL_TAC "hom") THENL
   [EXPAND_TAC "ad" THEN ASM_SIMP_TAC[HOM_MODULE_GEN; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a m x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
            ==> SND(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K)) a m x =
                SND(free_module k {i:num | i < 2}) a (m x)`
  (LABEL_TAC "smul") THENL
   [EXPAND_TAC "ad" THEN ASM_SIMP_TAC[HOM_MODULE_GEN; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m m' x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> group_mul (FST(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K))) m m' x =
                 group_mul (FST(free_module k {i:num | i < 2})) (m x) (m' x)`
  (LABEL_TAC "mul") THENL
   [EXPAND_TAC "ad" THEN ASM_SIMP_TAC[HOM_MODULE_MUL_APPLY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m m'. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K))) /\
           m' IN group_carrier(FST ad) /\
           (!x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
                ==> m x = m' x)
           ==> m = m'`
  (LABEL_TAC "ext") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC
     `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a m. a IN ring_carrier k /\
          m IN group_carrier(FST(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K)))
          ==> SND ad a m IN group_carrier(FST ad)`
  (LABEL_TAC "clo") THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `FST(ad:((num->K)->num->K)group#
              (K->((num->K)->num->K)->(num->K)->num->K))`;
      `SND(ad:((num->K)->num->K)group#
              (K->((num->K)->num->K)->(num->K)->num->K))`]
     MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K)))
        ==> (tw:((num->K)->num->K)->(num->K)->num->K) m IN
            group_carrier(FST ad)`
  (LABEL_TAC "twc") THENL
   [X_GEN_TAC `m:(num->K)->num->K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `b = \y:num->K. SND(free_module (k:K ring) {i:num | i < 2})
                      (ring_of_num k n2)
                      ((act:X->(num->K)->num->K) (group_inv G s) y)` THEN
  SUBGOAL_THEN
   `!m x. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K))) /\
          x IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> (tw:((num->K)->num->K)->(num->K)->num->K) m x =
              b (m ((act:X->(num->K)->num->K) s x))`
  (LABEL_TAC "Tx") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "Ad" THEN
    REWRITE_TAC[hom_module_action] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV_INV] THEN
    EXPAND_TAC "b" THEN REWRITE_TAC[];
    REMOVE_THEN "twdef" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> (b:(num->K)->num->K) y =
            group_div (FST(free_module k {i:num | i < 2}))
             (SND(free_module k {i:num | i < 2}) (ring_of_num k n1) y)
             ((act:X->(num->K)->num->K) s y)`
  (LABEL_TAC "b") THENL
   [X_GEN_TAC `y:num->K` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `G:X group`; `free_module (k:K ring) {i:num | i < 2}`;
      `act:X->(num->K)->num->K`; `s:X`; `y:num->K`]
     GROUP_MODULE_ACTION_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `(act:X->(num->K)->num->K) (group_inv G s) y IN
      group_carrier(FST(free_module k {i:num | i < 2})) /\
      act s y IN group_carrier(FST(free_module k {i:num | i < 2}))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `(act:X->(num->K)->num->K) s`;
      `(act:X->(num->K)->num->K) (group_inv G s) y`]
     FREE_MODULE_2_CAYLEY_HAMILTON_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
    MAP_EVERY EXISTS_TAC
     [`FST(free_module (k:K ring) {i:num | i < 2})`;
      `(act:X->(num->K)->num->K) s y`] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_CANCEL; FREE_MODULE_2_CLOSED;
                 RING_OF_NUM];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(tw:((num->K)->num->K)->(num->K)->num->K) f IN
    group_carrier(FST(ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K))) /\
    tw(tw f) IN group_carrier(FST ad) /\
    tw(tw(tw f)) IN group_carrier(FST ad)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `FST(ad:((num->K)->num->K)group#
            (K->((num->K)->num->K)->(num->K)->num->K))`;
    `SND(ad:((num->K)->num->K)group#
            (K->((num->K)->num->K)->(num->K)->num->K))`]
   MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  USE_THEN "ext" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; RING_OF_NUM];
    ASM_SIMP_TAC[GROUP_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(act:X->(num->K)->num->K) s x IN
    group_carrier(FST(free_module k {i:num | i < 2})) /\
    act s (act s x) IN group_carrier(FST(free_module k {i:num | i < 2})) /\
    act s (act s (act s x)) IN
    group_carrier(FST(free_module k {i:num | i < 2}))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
  USE_THEN "hom" (MP_TAC o SPEC `f:(num->K)->num->K`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  GEN_REWRITE_TAC LAND_CONV [MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fs")) THEN
  FIRST_ASSUM(LABEL_TAC "fd" o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> (f:(num->K)->num->K) v IN
            group_carrier(FST(free_module k {i:num | i < 2}))`
  (LABEL_TAC "fc") THENL
   [FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `(act:X->(num->K)->num->K) s`; `b:(num->K)->num->K`;
    `(f:(num->K)->num->K) x`;
    `(f:(num->K)->num->K) ((act:X->(num->K)->num->K) s x)`;
    `(f:(num->K)->num->K) ((act:X->(num->K)->num->K) s (act s x))`;
    `(f:(num->K)->num->K)
     ((act:X->(num->K)->num->K) s (act s (act s x)))`]
   FREE_MODULE_2_ADJUGATE_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `(act:X->(num->K)->num->K) s`; `x:num->K`]
     FREE_MODULE_2_CAYLEY_HAMILTON) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_OF_NUM];
    MP_TAC(ISPECL
     [`k:K ring`; `(act:X->(num->K)->num->K) s`;
      `(act:X->(num->K)->num->K) s x`]
     FREE_MODULE_2_CAYLEY_HAMILTON) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The leading coefficient under the map tw = det(sg) ac(sg^-1) of a module  *)
(* over k: for an inertia element sg with sg z0 = a z0, the composition of a *)
(* character with tw is a character, and its leading coefficient is a^l      *)
(* times the one of the character.                                           *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_KUMMER_COEFFICIENT_TWIST = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi sg a u
    tw.
        padic_tame_context (p,c,h,g) e z0 /\ ~(l = 0) /\
        field k /\ ring_char k = p /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        z IN crossed_homomorphisms
               (galois_group(padic_number_field p,c) h) M ac /\
        group_homomorphism(FST M,unit_group c) chi /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
        (!m. m IN group_carrier(FST M)
             ==> tw m =
                 SND M (ring_of_int k (cyclotomic_character c p sg))
                  (ac (group_inv (galois_group(padic_number_field p,c) h) sg)
                      m)) /\
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u
        ==> group_homomorphism(FST M,unit_group c) (\m. chi(tw m)) /\
            padic_tame_kummer_coefficient (p,c,h,g) z0 l z
              (\m. chi(tw m)) (ring_mul c (ring_pow c a l) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:C->C) IN padic_inertia_group (p,c,h,g)` THEN
    SIMP_TAC[IN_PADIC_INERTIA_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (z:(C->C)->B) s IN group_carrier(FST(M:B group#(K->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:(C->C)->B) IN crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (M:B group#(K->B->B)) ac` THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(K->B->B)))
        ==> group_pow (FST M) x p = group_id(FST M)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `p:num`)) THEN
    MATCH_MP_TAC MODULE_GROUP_POW_RING_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `s':C->C =
    group_inv (galois_group(padic_number_field p,(c:C ring)) h) sg` THEN
  SUBGOAL_THEN
   `(s':C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s'" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(M:B group#(K->B->B)))
        ==> (tw:B->B) m IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `FST(M:B group#(K->B->B))`; `SND(M:B group#(K->B->B))`]
     MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(FST(M:B group#(K->B->B)),unit_group c)
     (\m. (chi:B->C)(tw m))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(FST(M:B group#(K->B->B)),unit_group c)
       (chi:B->C)` THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(tw:B->B) (group_mul (FST(M:B group#(K->B->B))) x y) =
      group_mul (FST M) (tw x) (tw y)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `FST(M:B group#(K->B->B))`; `SND(M:B group#(K->B->B))`]
       MODULE_SMUL_MUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_MUL; RING_OF_INT]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `z:(C->C)->B`; `chi:B->C`; `sg:C->C`; `a:C`; `u:C`])
    PADIC_TAME_KUMMER_COEFFICIENT_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC PADIC_TAME_KUMMER_COEFFICIENT_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`M:B group#(K->B->B)`;
    `\m:B. (sg:C->C)(chi((ac:(C->C)->B->B) s' m))`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `sg:C->C`;
     `ring_of_int (k:K ring) (cyclotomic_character (c:C ring) p sg)`;
     `chi:B->C`; `m:B`]) PADIC_PLANE_CONJUGATE_CHARACTER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products and powers of characters with values in the units of a ring.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_UNIT_GROUP_PRODUCT = prove
 (`!(G:B group) (c:C ring) chi chi'.
        group_homomorphism(G,unit_group c) chi /\
        group_homomorphism(G,unit_group c) chi'
        ==> group_homomorphism(G,unit_group c)
              (\m. ring_mul c (chi m) (chi' m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`chi:B->C`; `chi':B->C`; `G:B group`; `unit_group (c:C ring)`]
   ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
  ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP]);;

let GROUP_HOMOMORPHISM_UNIT_GROUP_POWER = prove
 (`!(G:B group) (c:C ring) chi n.
        group_homomorphism(G,unit_group c) chi
        ==> group_homomorphism(G,unit_group c) (\m. ring_pow c (chi m) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:B group`; `unit_group (c:C ring)`; `unit_group (c:C ring)`;
    `chi:B->C`; `\x:C. group_pow (unit_group c) x n`]
   GROUP_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP] THEN
  REWRITE_TAC[o_DEF; UNIT_GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The unit ball of a nonarchimedean absolute value is closed under the ring *)
(* operations.                                                               *)
(* ------------------------------------------------------------------------- *)

let ULTRAMETRIC_UNIT_BALL_CLOSED = prove
 (`!(c:A ring) g.
        ~(ring_1 c = ring_0 c) /\ nonarchimedean_absolute_value c g
        ==> (!x y. (x IN ring_carrier c /\ g x <= &1) /\
                   (y IN ring_carrier c /\ g y <= &1)
                   ==> ring_add c x y IN ring_carrier c /\
                       g(ring_add c x y) <= &1) /\
            (!x y. (x IN ring_carrier c /\ g x <= &1) /\
                   (y IN ring_carrier c /\ g y <= &1)
                   ==> ring_sub c x y IN ring_carrier c /\
                       g(ring_sub c x y) <= &1) /\
            (!x y. (x IN ring_carrier c /\ g x <= &1) /\
                   (y IN ring_carrier c /\ g y <= &1)
                   ==> ring_mul c x y IN ring_carrier c /\
                       g(ring_mul c x y) <= &1) /\
            (!x n. x IN ring_carrier c /\ g x <= &1
                   ==> ring_pow c x n IN ring_carrier c /\
                       g(ring_pow c x n) <= &1) /\
            (!n. ring_of_num c n IN ring_carrier c /\
                 g(ring_of_num c n) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    MATCH_MP_TAC ULTRAMETRIC_SUB_LE THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) * b <= &1 * &1 ==> a * b <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:A ring` THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:A ring` THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The p-th power is additive on the unit ball modulo the maximal ideal: the *)
(* residue field has characteristic p.                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIT_BALL_FROBENIUS_ADD = prove
 (`!p (c:C ring) h g e z0 x y.
        padic_tame_context (p,c,h,g) e z0 /\
        x IN ring_carrier c /\ y IN ring_carrier c /\
        g x <= &1 /\ g y <= &1
        ==> g(ring_sub c (ring_pow c (ring_add c x y) p)
                         (ring_add c (ring_pow c x p) (ring_pow c y p))) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
  DISCH_THEN(fun raw ->
    MP_TAC(ISPECL ptc_ctx PADIC_UNIT_BALL_PLACE) THEN REWRITE_TAC[raw]) THEN
  SUBGOAL_THEN
   `(x:C) IN {x | x IN ring_carrier c /\ (g:C->real) x <= &1} /\
    (y:C) IN {x | x IN ring_carrier c /\ (g:C->real) x <= &1}`
  MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `B = {x:C | x IN ring_carrier c /\ (g:C->real) x <= &1}` THEN
  ABBREV_TAC `mm = {x:C | x IN ring_carrier c /\ (g:C->real) x < &1}` THEN
  STRIP_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [5; 6; 10]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  ABBREV_TAC `sb = subring_generated c (B:C->bool)` THEN
  SUBGOAL_THEN
   `(x:C) IN ring_carrier sb /\ (y:C) IN ring_carrier sb`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `ring_carrier (sb:C ring)`)) THEN
  MP_TAC(ISPECL
   [`sb:C ring`; `mm:C->bool`;
    `ring_pow sb (ring_add sb x y) p:C`;
    `ring_add sb (ring_pow sb x p) (ring_pow sb y p):C`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[RING_ADD; RING_POW] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD; RING_POW]) THEN
  MP_TAC(ISPECL
   [`quotient_ring sb (mm:C->bool)`; `ring_coset sb mm (x:C)`;
    `ring_coset sb mm (y:C)`] RING_BINOMIAL_FRESHMAN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `sb:C ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  EXPAND_TAC "sb" THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED] THEN
  EXPAND_TAC "mm" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The levels between p^2 - 2 and p^2 + p other than p^2 + 1 are not         *)
(* congruent to p + 1, 2 or 2 p modulo p^2 - 1.                              *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_STEP_ARITH = prove
 (`!p l m. prime p /\ ~(p = 2) /\
           p EXP 2 - 2 <= l /\ l < p EXP 2 + p /\ ~(l = p EXP 2 + 1) /\
           (m = p + 1 \/ m = 2 \/ m = 2 * p)
           ==> ~((l == m) (mod (p EXP 2 - 1)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 * p <= p EXP 2` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2; LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = p EXP 2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `l = q - 2` THENL
   [MP_TAC(SPECL [`l:num`; `m:num`; `q - 1`] CONG_IMP_EQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`l - (q - 1)`; `m:num`; `q - 1`] CONG_IMP_EQ) THEN
    SUBGOAL_THEN `(l - (q - 1) == m) (mod (q - 1))` ASSUME_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!n j m:num. (n + j == m) (mod n) ==> (j == m) (mod n)`) THEN
      SUBGOAL_THEN `(q - 1) + (l - (q - 1)) = l` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A tactic for goals "t IN ring_carrier c /\ g t <= &1" with t built by the *)
(* ring operations: it uses the five closure statements of the lemma above   *)
(* among the assumptions.                                                    *)
(* ------------------------------------------------------------------------- *)

let ULTRAMETRIC_UNIT_BALL_TAC : tactic =
  let rec tac (asl,w as gl) =
    match lhand(lhand w) with
      Comb(Comb(Comb(Const(("ring_add" | "ring_sub" | "ring_mul"),_),_),_),_)
        -> (FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN tac) gl
    | Comb(Comb(Comb(Const("ring_pow",_),_),_),_)
        -> (FIRST_ASSUM MATCH_MP_TAC THEN tac) gl
    | _ -> ASM_REWRITE_TAC[REAL_LE_REFL] gl in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The valuation side of the cubic relation: if u (x - tn)-multiples vanish  *)
(* modulo the maximal ideal in the shape of the cubic with the trace tn and  *)
(* the determinant dn congruent to a + b and a b, and x is congruent to none *)
(* of a b, a^2, b^2, then u lies in the maximal ideal.                       *)
(* ------------------------------------------------------------------------- *)

let ULTRAMETRIC_TWIST_CUBIC_UNIT =
  let UBS_TAC tms =
    let ub = `(t:A) IN ring_carrier c /\ (g:A->real) t <= &1` in
    MAP_EVERY (fun tm ->
      SUBGOAL_THEN (subst [tm,`t:A`] ub) STRIP_ASSUME_TAC THENL
       [ULTRAMETRIC_UNIT_BALL_TAC; ALL_TAC]) tms
  and lemma1 = prove
   (`!a b:real. &0 <= a /\ a < &1 /\ &0 <= b /\ b <= &1 ==> a * b < &1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `a * &1:real` THEN ASM_SIMP_TAC[REAL_LE_LMUL] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID])
  and lemma2 = prove
   (`!a b c:real. &1 <= a /\ &1 <= b /\ &1 <= c ==> &1 <= a * b * c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 * &1 <= (b:real) * c` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 * (&1 * &1) <= (a:real) * b * c` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_POS] THEN
      REAL_ARITH_TAC;
      REAL_ARITH_TAC])
  and lemma3 = prove
   (`!a b:real. &0 <= a /\ &1 <= b /\ a * b < &1 ==> a < &1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(a:real) * b` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]) in
  prove
 (`!(c:A ring) g u x a b tn dn.
        ~(ring_1 c = ring_0 c) /\ nonarchimedean_absolute_value c g /\
        u IN ring_carrier c /\
        (x IN ring_carrier c /\ g x <= &1) /\
        (a IN ring_carrier c /\ g a <= &1) /\
        (b IN ring_carrier c /\ g b <= &1) /\
        (tn IN ring_carrier c /\ g tn <= &1) /\
        (dn IN ring_carrier c /\ g dn <= &1) /\
        g(ring_sub c tn (ring_add c a b)) < &1 /\
        g(ring_sub c dn (ring_mul c a b)) < &1 /\
        ~(g(ring_sub c x (ring_mul c a b)) < &1) /\
        ~(g(ring_sub c x (ring_pow c a 2)) < &1) /\
        ~(g(ring_sub c x (ring_pow c b 2)) < &1) /\
        g(ring_sub c
           (ring_add c (ring_mul c x (ring_mul c x (ring_mul c x u)))
             (ring_add c (ring_mul c dn (ring_mul c x (ring_mul c x u)))
                         (ring_mul c (ring_mul c dn (ring_pow c tn 2))
                                     (ring_mul c x u))))
           (ring_add c (ring_mul c (ring_pow c tn 2)
                                   (ring_mul c x (ring_mul c x u)))
             (ring_add c (ring_mul c (ring_pow c dn 2) (ring_mul c x u))
                         (ring_mul c (ring_pow c dn 3) u)))) < &1
        ==> g u < &1`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 13 (DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`c:A ring`; `g:A->real`] ULTRAMETRIC_UNIT_BALL_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UBS_TAC
   [`ring_sub c x (ring_mul c a b):A`;
    `ring_sub c x (ring_pow c a 2):A`;
    `ring_sub c x (ring_pow c b 2):A`;
    `ring_sub c tn (ring_add c a b):A`;
    `ring_sub c dn (ring_mul c a b):A`;
    `ring_mul c (ring_add c tn (ring_add c a b))
                (ring_sub c (ring_mul c dn x) (ring_pow c x 2)):A`;
    `ring_sub c
      (ring_sub c
        (ring_add c (ring_pow c x 2)
                    (ring_mul c (ring_pow c (ring_add c a b) 2) x))
        (ring_mul c (ring_add c dn (ring_mul c a b)) x))
      (ring_add c (ring_pow c dn 2)
        (ring_add c (ring_mul c dn (ring_mul c a b))
                    (ring_pow c (ring_mul c a b) 2))):A`;
    `ring_sub c
      (ring_add c (ring_pow c x 3)
        (ring_add c (ring_mul c dn (ring_pow c x 2))
                    (ring_mul c (ring_mul c dn (ring_pow c tn 2)) x)))
      (ring_add c (ring_mul c (ring_pow c tn 2) (ring_pow c x 2))
        (ring_add c (ring_mul c (ring_pow c dn 2) x)
                    (ring_pow c dn 3))):A`] THEN
  ABBREV_TAC `f1:A = ring_sub c x (ring_mul c a b)` THEN
  ABBREV_TAC `f2:A = ring_sub c x (ring_pow c a 2)` THEN
  ABBREV_TAC `f3:A = ring_sub c x (ring_pow c b 2)` THEN
  ABBREV_TAC `d1:A = ring_sub c tn (ring_add c a b)` THEN
  ABBREV_TAC `d2:A = ring_sub c dn (ring_mul c a b)` THEN
  ABBREV_TAC
   `aa1:A = ring_mul c (ring_add c tn (ring_add c a b))
                       (ring_sub c (ring_mul c dn x) (ring_pow c x 2))` THEN
  ABBREV_TAC
   `aa2:A =
    ring_sub c
      (ring_sub c
        (ring_add c (ring_pow c x 2)
                    (ring_mul c (ring_pow c (ring_add c a b) 2) x))
        (ring_mul c (ring_add c dn (ring_mul c a b)) x))
      (ring_add c (ring_pow c dn 2)
        (ring_add c (ring_mul c dn (ring_mul c a b))
                    (ring_pow c (ring_mul c a b) 2)))` THEN
  ABBREV_TAC
   `pn:A =
    ring_sub c
      (ring_add c (ring_pow c x 3)
        (ring_add c (ring_mul c dn (ring_pow c x 2))
                    (ring_mul c (ring_mul c dn (ring_pow c tn 2)) x)))
      (ring_add c (ring_mul c (ring_pow c tn 2) (ring_pow c x 2))
        (ring_add c (ring_mul c (ring_pow c dn 2) x)
                    (ring_pow c dn 3)))` THEN
  SUBGOAL_THEN
   `ring_sub c
     (ring_add c (ring_mul c x (ring_mul c x (ring_mul c x u)))
       (ring_add c (ring_mul c dn (ring_mul c x (ring_mul c x u)))
                   (ring_mul c (ring_mul c dn (ring_pow c tn 2))
                               (ring_mul c x u))))
     (ring_add c (ring_mul c (ring_pow c tn 2)
                             (ring_mul c x (ring_mul c x u)))
       (ring_add c (ring_mul c (ring_pow c dn 2) (ring_mul c x u))
                   (ring_mul c (ring_pow c dn 3) u))):A =
    ring_mul c u pn`
  SUBST1_TAC THENL
   [EXPAND_TAC "pn" THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  SUBGOAL_THEN `~((g:A->real) pn < &1)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->real)(ring_mul c f1 (ring_mul c f2 f3)) < &1`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul c f1 (ring_mul c f2 f3):A =
        ring_sub c pn (ring_add c (ring_mul c d1 aa1) (ring_mul c d2 aa2))`
      SUBST1_TAC THENL
       [MAP_EVERY EXPAND_TAC
         ["f1"; "f2"; "f3"; "pn"; "d1"; "d2"; "aa1"; "aa2"] THEN
        RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC ULTRAMETRIC_SUB_LT THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      MATCH_MP_TAC ULTRAMETRIC_ADD_LT THEN
      ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
      CONJ_TAC THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
      EXISTS_TAC `c:A ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_MUL; REAL_NOT_LT] THEN
      MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LT]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC lemma3 THEN
  EXISTS_TAC `(g:A->real) pn` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:A ring` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[GSYM REAL_NOT_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The pieces without a character: for l between p^2 - 2 and p^2 + p, prime  *)
(* to p and other than p^2 + 1, a cocycle of level l has level l + 1. Take   *)
(* an inertia element sg with sg z0 = a z0 for a root of unity a of order    *)
(* p^2 - 1; it acts on the plane with trace n1 = a + a^p and determinant     *)
(* n2 = a^(p+1) modulo the maximal ideal. The leading coefficient u of       *)
(* (z,chi) is multiplied by x = a^l when chi is composed with tw, and the    *)
(* cubic relation of tw gives u P(x) = 0 modulo the maximal ideal with       *)
(* P(x) = (x - a^(p+1)) (x - a^2) (x - a^(2p)), a unit.                      *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_KUMMER_COCYCLES_STEP_GEN =
  let adt,bdt,zt,gt,twt,c0,c1,c2,c3,u0,u1,u2,u3,
      cl2,cl1,cl21,cl,ul2,ul1,ul21,ul,
      cr2,cr1,cr0,cr10,cr,ur2,ur1,ur0,ur10,ur,CPOW_TAC,CMUL_TAC =
    let mv = `m:(num->K)->num->K`
    and adt = `ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K)`
    and bdt = `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`
    and zt = `z:(C->C)->(num->K)->num->K`
    and twt = `tw:((num->K)->num->K)->(num->K)->num->K`
    and c0 = `chi:((num->K)->num->K)->C`
    and u0 = `u:C` in
    let gt = mk_icomb(`FST:(A#B)->A`,adt) in
    let app chi =
      let t = mk_comb(chi,mv) in
      try rand(concl(BETA_CONV t)) with Failure _ -> t in
    let twp t = mk_comb(twt,t) in
    let c1 = mk_abs(mv,mk_comb(c0,twp mv))
    and c2 = mk_abs(mv,mk_comb(c0,twp(twp mv)))
    and c3 = mk_abs(mv,mk_comb(c0,twp(twp(twp mv)))) in
    let xu t = list_mk_comb(`ring_mul (c:C ring)`,[`x:C`; t]) in
    let u1 = xu u0 in
    let u2 = xu u1 in
    let u3 = xu u2 in
    let pw chi n = mk_abs(mv,list_mk_comb(`ring_pow (c:C ring)`,[app chi; n]))
    and pr chi chi' =
      mk_abs(mv,list_mk_comb(`ring_mul (c:C ring)`,[app chi; app chi']))
    and cf n t =
      list_mk_comb(`ring_mul (c:C ring)`,
                   [mk_comb(`ring_of_num (c:C ring)`,n); t])
    and sm s t = list_mk_comb(`ring_add (c:C ring)`,[s; t]) in
    let cl2 = pw c2 `n2:num` and ul2 = cf `n2:num` u2
    and cl1 = pw c1 `n2 * n1 EXP 2` and ul1 = cf `n2 * n1 EXP 2` u1
    and cr2 = pw c2 `n1 EXP 2` and ur2 = cf `n1 EXP 2` u2
    and cr1 = pw c1 `n2 EXP 2` and ur1 = cf `n2 EXP 2` u1
    and cr0 = pw c0 `n2 EXP 3` and ur0 = cf `n2 EXP 3` u0 in
    let cl21 = pr cl2 cl1 and ul21 = sm ul2 ul1
    and cr10 = pr cr1 cr0 and ur10 = sm ur1 ur0 in
    let cl = pr c3 cl21 and ul = sm u3 ul21
    and cr = pr cr2 cr10 and ur = sm ur2 ur10 in
    let CPOW_TAC chi u n =
      MP_TAC(ISPECL [gt; `c:C ring`; chi; n]
        GROUP_HOMOMORPHISM_UNIT_GROUP_POWER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `l:num`; adt; zt; chi; u])
        PADIC_TAME_KUMMER_COEFFICIENT_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC n) THEN DISCH_TAC
    and CMUL_TAC chi chi' u u' =
      MP_TAC(ISPECL [gt; `c:C ring`; chi; chi']
        GROUP_HOMOMORPHISM_UNIT_GROUP_PRODUCT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `l:num`; adt; zt; chi; chi'; u; u'])
        PADIC_TAME_KUMMER_COEFFICIENT_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC in
    adt,bdt,zt,gt,twt,c0,c1,c2,c3,u0,u1,u2,u3,
    cl2,cl1,cl21,cl,ul2,ul1,ul21,ul,
    cr2,cr1,cr0,cr10,cr,ur2,ur1,ur0,ur10,ur,CPOW_TAC,CMUL_TAC in
  prove
 (`!p (c:C ring) h g (k:K ring) act z0 l.
        padic_tame_context (p,c,h,g) (p EXP 2 - 1) z0 /\ ~(p = 2) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_det k (free_module k {i:num | i < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST(free_module k {i:num | i < 2}))
               ==> act t x = x) /\
        (!sg a n. sg IN padic_inertia_group (p,c,h,g) /\
                  a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
                  g(ring_sub c (ring_of_num c n)
                               (ring_add c a (ring_pow c a p))) < &1
                  ==> module_trace k (free_module k {i:num | i < 2})
                        (act sg) = ring_of_num k n) /\
        (!sg a n. sg IN padic_inertia_group (p,c,h,g) /\
                  a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
                  g(ring_sub c (ring_of_num c n) (ring_pow c a (p + 1))) < &1
                  ==> module_det k (free_module k {i:num | i < 2})
                        (act sg) = ring_of_num k n) /\
        p EXP 2 - 2 <= l /\ l < p EXP 2 + p /\ ~(p divides l) /\
        ~(l = p EXP 2 + 1)
        ==> padic_tame_kummer_cocycles (p,c,h,g) z0 l
              (hom_module k (free_module k {i:num | i < 2},
                             free_module k {i:num | i < 2}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < 2}) act act) SUBSET
            padic_tame_kummer_cocycles (p,c,h,g) z0 (l + 1)
              (hom_module k (free_module k {i:num | i < 2},
                             free_module k {i:num | i < 2}))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {i:num | i < 2}) act act)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "det") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tame") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dt") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `4 <= p EXP 2` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2] THEN
    MP_TAC(SPECL [`2`; `p:num`; `2`; `p:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(p EXP 2 - 1 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `l:num`] PADIC_TAME_TOP_ARITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_1 (k:K ring) = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (galois_group(padic_number_field p,(c:C ring)) h)
      (free_module k {i:num | i < 2}) (act:(C->C)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]);
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `k:K ring`; `act:(C->C)->(num->K)->num->K`])
    PADIC_PLANE_ADJOINT_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ad = hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2})` THEN
  ABBREV_TAC
   `Ad = hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
           (free_module (k:K ring) {i:num | i < 2}) act act` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [1; 4; 5]) THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `p EXP 2 - 1`])
    PADIC_PRIMITIVE_ROOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow c (a:C) (p EXP 2 - 1) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `a:C`])
    (PTF PADIC_TAME_CHARACTER_ONTO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:C->C) IN padic_inertia_group (p,c,h,g)` THEN
    SIMP_TAC[IN_PADIC_INERTIA_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `sg:C->C`; `a:C`])
    PADIC_TAME_CHARACTER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow c (a:C) p IN ring_carrier c /\
    (g:C->real)(ring_pow c a p) = &1 /\
    ring_pow c a l IN ring_carrier c /\
    g(ring_pow c a l) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_POW_ONE; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (ring_pow c (a:C) p) p = a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN
    SUBGOAL_THEN `p * p = (p EXP 2 - 1) + 1` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (a:C) (p + 1) = ring_mul c a (ring_pow c a p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_pow c (ring_pow c (a:C) j) (p EXP 2 - 1) = ring_1 c`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (m = p + 1 \/ m = 2 \/ m = 2 * p)
        ==> ~((g:C->real)(ring_sub c (ring_pow c a l) (ring_pow c a m)) < &1)`
  (LABEL_TAC "nc") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `l:num`; `m:num`] PADIC_UNIPOTENT_STEP_ARITH) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `a:C`; `l:num`; `m:num`] RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL (ptc_ctx @
      [`ring_pow c (a:C) l`; `ring_pow c (a:C) m`; `p EXP 2 - 1`;
       `p EXP 2 - 1`; `p EXP 2 - 1`; `z0:C`])
      (PTB PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((g:C->real)(ring_sub c (ring_pow c a l)
                              (ring_mul c a (ring_pow c a p))) < &1) /\
    ~(g(ring_sub c (ring_pow c a l) (ring_pow c a 2)) < &1) /\
    ~(g(ring_sub c (ring_pow c a l) (ring_pow c (ring_pow c a p) 2)) < &1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nc" (MP_TAC o SPEC `p + 1`) THEN
      ANTS_TAC THENL [REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      USE_THEN "nc" (MP_TAC o SPEC `2`) THEN
      ANTS_TAC THENL [REWRITE_TAC[]; REWRITE_TAC[]];
      USE_THEN "nc" (MP_TAC o SPEC `p * 2`) THEN
      ANTS_TAC THENL [ARITH_TAC; ASM_SIMP_TAC[RING_POW_POW]]];
    REMOVE_THEN "nc" (K ALL_TAC)] THEN
  ABBREV_TAC `b:C = ring_pow c a p` THEN
  ABBREV_TAC `x:C = ring_pow c a l` THEN
  SUBGOAL_THEN `ring_pow c (ring_mul c a b) p:C = ring_mul c a b`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `ring_mul c a b:C`])
    PADIC_UNIT_BALL_FROBENIUS_FIXED_NUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB_REFL; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_0] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `n2:num`)] THEN
  SUBGOAL_THEN
   `ring_add c a b IN ring_carrier c /\ (g:C->real)(ring_add c a b) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD] THEN MATCH_MP_TAC ULTRAMETRIC_ADD_LE THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `ring_add c a b:C`])
    PADIC_UNIT_BALL_FROBENIUS_FIXED_NUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `a:C`; `b:C`])
      PADIC_UNIT_BALL_FROBENIUS_ADD) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    SUBGOAL_THEN `ring_add c b a:C = ring_add c a b` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `n1:num`)] THEN
  USE_THEN "tr" (MP_TAC o SPECL [`sg:C->C`; `a:C`; `n1:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "dt" (MP_TAC o SPECL [`sg:C->C`; `a:C`; `n2:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "det" (MP_TAC o SPEC `sg:C->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["tr"; "dt"; "det"] THEN
  ABBREV_TAC
   `tw = \m:(num->K)->num->K.
           SND(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (ring_of_num k n2)
              ((Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)
                 (group_inv (galois_group(padic_number_field p,(c:C ring)) h)
                            sg) m)` THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K)))
        ==> (tw:((num->K)->num->K)->(num->K)->num->K) m =
            SND ad (ring_of_num k n2)
              ((Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)
                 (group_inv (galois_group(padic_number_field p,(c:C ring)) h)
                            sg) m)`
  (LABEL_TAC "twn") THENL
   [EXPAND_TAC "tw" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = twt)) THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K)))
        ==> (tw:((num->K)->num->K)->(num->K)->num->K) m IN
            group_carrier(FST ad) /\
            group_mul (FST ad) (tw(tw(tw m)))
             (group_mul (FST ad)
               (group_pow (FST ad) (tw(tw m)) n2)
               (group_pow (FST ad) (tw m) (n2 * n1 EXP 2))) =
            group_mul (FST ad)
             (group_pow (FST ad) (tw(tw m)) (n1 EXP 2))
             (group_mul (FST ad)
               (group_pow (FST ad) (tw m) (n2 EXP 2))
               (group_pow (FST ad) m (n2 EXP 3)))`
  (LABEL_TAC "cub") THENL
   [X_GEN_TAC `m:(num->K)->num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
      `act:(C->C)->(num->K)->num->K`; `sg:C->C`; twt; `n1:num`; `n2:num`;
      `m:(num->K)->num->K`] PLANE_ADJOINT_TWIST_CUBIC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K)))
        ==> (tw:((num->K)->num->K)->(num->K)->num->K) m IN
            group_carrier(FST ad)`
  (LABEL_TAC "twc") THENL
   [X_GEN_TAC `m:(num->K)->num->K` THEN DISCH_TAC THEN
    USE_THEN "cub" (MP_TAC o SPEC `m:(num->K)->num->K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC zt THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `l:num`; adt; bdt])
    PADIC_TAME_KUMMER_COCYCLES_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC zt) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(z:(C->C)->(num->K)->num->K) IN
    crossed_homomorphisms (galois_group(padic_number_field p,(c:C ring)) h)
      (ad:((num->K)->num->K)group#
          (K->((num->K)->num->K)->(num->K)->num->K))
      (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t ->
        is_const t &&
        fst(dest_const t) = "continuous_crossed_homomorphisms"))
       (concl th))) THEN
    SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_number_field p,(c:C ring)) h)
        ==> (z:(C->C)->(num->K)->num->K) s IN
            group_carrier(FST(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "crossed_homomorphisms"))
       (concl th))) THEN
    SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [c0; `y:C`] THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "chp" o REWRITE_RULE[UNIT_GROUP_POW] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [gt; `c:C ring`; c0] GROUP_HOMOMORPHISM_UNIT_GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "chm") THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `l:num`; adt; bdt; zt; c0])
    PADIC_TAME_KUMMER_COEFFICIENT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC u0) THEN
  SUBGOAL_THEN `(g:C->real) u < &1` ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL (ptc_ctx @
      [`p EXP 2 - 1`; `z0:C`; `l:num`; adt; zt; c0; u0; `y:C`])
      PADIC_TAME_KUMMER_COEFFICIENT_SMALL) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_kummer_coefficient]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `l:num`; `k:K ring`; adt; bdt; zt; c0;
     `sg:C->C`; `a:C`; u0; twt]) PADIC_TAME_KUMMER_COEFFICIENT_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `l:num`; `k:K ring`; adt; bdt; zt; c1;
     `sg:C->C`; `a:C`; u1; twt]) PADIC_TAME_KUMMER_COEFFICIENT_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `l:num`; `k:K ring`; adt; bdt; zt; c2;
     `sg:C->C`; `a:C`; u2; twt]) PADIC_TAME_KUMMER_COEFFICIENT_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CPOW_TAC c2 u2 `n2:num` THEN
  CPOW_TAC c1 u1 `n2 * n1 EXP 2` THEN
  CMUL_TAC cl2 cl1 ul2 ul1 THEN
  CMUL_TAC c3 cl21 u3 ul21 THEN
  CPOW_TAC c2 u2 `n1 EXP 2` THEN
  CPOW_TAC c1 u1 `n2 EXP 2` THEN
  CPOW_TAC c0 u0 `n2 EXP 3` THEN
  CMUL_TAC cr1 cr0 ur1 ur0 THEN
  CMUL_TAC cr2 cr10 ur2 ur10 THEN
  MP_TAC(ISPECL (ptc_ctx @ [`z0:C`; `l:num`; adt; zt; cl; cr; ul])
    PADIC_TAME_KUMMER_COEFFICIENT_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `m:(num->K)->num->K` THEN DISCH_TAC THEN
    REMOVE_THEN "twn" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `(tw:((num->K)->num->K)->(num->K)->num->K) m IN
      group_carrier(FST(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K))) /\
      tw(tw m) IN group_carrier(FST ad) /\
      tw(tw(tw m)) IN group_carrier(FST ad)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT(USE_THEN "twc" MATCH_MP_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "cub" (MP_TAC o SPEC `m:(num->K)->num->K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM c0 o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_POW];
    DISCH_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `l:num`; adt; zt; cr; ul; ur])
    PADIC_TAME_KUMMER_COEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN DISCH_TAC THEN
  MATCH_MP_TAC ULTRAMETRIC_TWIST_CUBIC_UNIT THEN
  MAP_EVERY EXISTS_TAC
   [`c:C ring`; `x:C`; `a:C`; `b:C`; `ring_of_num c n1:C`;
    `ring_of_num c n2:C`] THEN
  ASM_SIMP_TAC[RING_OF_NUM; NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM;
               REAL_LE_REFL]);;

let PADIC_UNIPOTENT_KUMMER_COCYCLES_STEP = prove
 (`!p (c:C ring) h g (k:K ring) act z0 l.
 prime p /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\ ~(p = 2) /\
 z0 IN ring_carrier c /\ ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
 field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
 discrete_group_module k (galois_group(padic_number_field p,c) h)
   (krull_topology(padic_number_field p,c) h) (free_module k {i:num | i < 2})
   act /\
 (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
      ==> module_det k (free_module k {i:num | i < 2}) (act t) =
          ring_of_int k (cyclotomic_character c p t)) /\
 (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 /\
        x IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> act t x = x) /\
 (!sg a n. sg IN group_carrier(galois_group(padic_number_field p,c) h) /\
           (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (sg y) y) < &1) /\
           a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
           g(ring_sub c (ring_of_num c n) (ring_add c a (ring_pow c a p))) < &1
           ==> module_trace k (free_module k {i:num | i < 2}) (act sg) =
             ring_of_num k n) /\
 (!sg a n. sg IN group_carrier(galois_group(padic_number_field p,c) h) /\
           (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (sg y) y) < &1) /\
           a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
           g(ring_sub c (ring_of_num c n) (ring_pow c a (p + 1))) < &1
           ==> module_det k (free_module k {i:num | i < 2}) (act sg) =
             ring_of_num k n) /\
 p EXP 2 - 2 <= l /\ l < p EXP 2 + p /\ ~(p divides l) /\
 ~(l = p EXP 2 + 1)
 ==> (padic_tame_kummer_cocycles (p,c,h,g) z0 (l) (hom_module k (free_module k
   {i:num | i < 2},free_module k {i:num | i < 2})) (hom_module_action
   (galois_group(padic_number_field p,c) h) (free_module k {i:num | i < 2})
   act act)) SUBSET
     (padic_tame_kummer_cocycles (p,c,h,g) z0 (l + 1) (hom_module k
       (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
       (hom_module_action (galois_group(padic_number_field p,c) h)
       (free_module k {i:num | i < 2}) act act))`,
  REPEAT GEN_TAC THEN PADIC_TAME_FOLD_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PADIC_UNIPOTENT_KUMMER_COCYCLES_STEP_GEN THEN
  ASM_REWRITE_TAC[padic_tame_context] THEN
  ASM_SIMP_TAC[PRIME_TAME_LEVEL_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The critical level: general facts. First a count of characters: the       *)
(* homomorphisms of a finite group G into the units of a field that are      *)
(* trivial on a subgroup n number at most the index of n (they are linearly  *)
(* independent functions on the cosets of n, by Dedekind's lemma).           *)
(* ------------------------------------------------------------------------- *)

let CARD_GROUP_HOMOMORPHISMS_UNITS_TRIVIAL_LE = prove
 (`!(G:A group) (l:B ring) n.
        field l /\ FINITE(group_carrier G) /\ n subgroup_of G
        ==> FINITE {f | group_homomorphism(G,unit_group l) f /\
                        f IN EXTENSIONAL(group_carrier G) /\
                        !x. x IN n ==> f x = ring_1 l} /\
            CARD {f | group_homomorphism(G,unit_group l) f /\
                      f IN EXTENSIONAL(group_carrier G) /\
                      !x. x IN n ==> f x = ring_1 l} * CARD n <=
            CARD(group_carrier G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `S = {f | group_homomorphism((G:A group),unit_group (l:B ring)) f /\
             f IN EXTENSIONAL(group_carrier G) /\
             !x. x IN n ==> f x = ring_1 l}` THEN
  ABBREV_TAC
   `Q = {right_coset (G:A group) n x | x | x IN group_carrier G}` THEN
  MP_TAC(ISPECL [`G:A group`; `n:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(Q:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (@y:A. y IN right_coset G n x) IN group_carrier G /\
            !f. f IN S
                ==> (f:A->B)(@y. y IN right_coset G n x) = f x`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@y:A. y IN right_coset G n x) IN right_coset G n x`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN
      REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `x:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    SPEC_TAC(`@y:A. y IN right_coset G n x`,`y:A`) THEN GEN_TAC THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
       SUBST1_TAC))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhand(concl th)) &&
      is_var(rand(concl th)))) THEN
    SUBGOAL_THEN `(u:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `f:A->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `l:B ring`; `f:A->B`; `u:A`; `x:A`]
      GROUP_HOMOMORPHISM_UNIT_GROUP_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC RING_MUL_LID THEN
    MP_TAC(ISPECL [`G:A group`; `l:B ring`; `f:A->B`; `x:A`]
      GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET S
        ==> CARD(t:(A->B)->bool) <= CARD(Q:(A->bool)->bool)`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `t:(A->B)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\(f:A->B) (C:A->bool). f(@y. y IN C)`;
      `t:(A->B)->bool`; `Q:(A->bool)->bool`]
     FUNCTIONS_INDEPENDENT_CARD_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `!f. f IN t
          ==> group_homomorphism((G:A group),unit_group (l:B ring)) f /\
              f IN EXTENSIONAL(group_carrier G) /\ f IN S`
    (LABEL_TAC "ts") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:A->B) IN S` MP_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      SIMP_TAC[] THEN EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:A->B`; `C:A->bool`] THEN
      EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      MP_TAC(ISPECL [`G:A group`; `l:B ring`; `f:A->B`;
                     `@y:A. y IN right_coset G n x`]
        GROUP_HOMOMORPHISM_UNIT_GROUP_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `cf:(A->B)->B` THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISMS_UNITS_INDEPENDENT_SET THEN
    EXISTS_TAC `G:A group` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:A->B`; `f':A->B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:A->B) IN EXTENSIONAL(group_carrier G) /\
        (f':A->B) IN EXTENSIONAL(group_carrier G)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_EXTENSIONAL] THEN
      UNDISCH_TAC `~(f:A->B = f')` THEN REWRITE_TAC[FUN_EQ_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset (G:A group) n x`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:A->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:(A->B)->bool) /\ CARD S <= CARD(Q:(A->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC
     `FINITE(S:(A->B)->bool) ==> CARD(Q:(A->bool)->bool) + 1 <= CARD S`
    THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CHOOSE_SUBSET_STRONG) THEN
      REWRITE_TAC[HAS_SIZE] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:(A->B)->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "fin" (MP_TAC o SPEC `t:(A->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN ARITH_TAC;
      POP_ASSUM MP_TAC THEN REWRITE_TAC[NOT_IMP] THEN SIMP_TAC[] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    can (find_term (fun t -> t = `Q:(A->bool)->bool`)) (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL]);;

(* The elements of a field of prime characteristic p fixed by the n-th power *)
(* of the Frobenius, n > 0, are a finite subfield.                           *)

let FROBENIUS_POWER_FIXED_FINITE_SUBFIELD = prove
 (`!(r:A ring) n.
        field r /\ prime(ring_char r) /\ ~(n = 0)
        ==> {x | x IN ring_carrier r /\
                 ring_pow r x (ring_char r EXP n) = x} subfield_of r /\
            FINITE {x | x IN ring_carrier r /\
                        ring_pow r x (ring_char r EXP n) = x}`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `\x:A. ring_pow r x (ring_char r EXP n)`]
      SUBFIELD_OF_FIXPOINTS) THEN
    ASM_SIMP_TAC[RING_ENDOMORPHISM_FROBENIUS_ITERATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= ring_char(r:A ring) EXP n` MP_TAC THENL
   [TRANS_TAC LE_TRANS `ring_char(r:A ring) EXP 1` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[EXP_1; PRIME_GE_2];
      REWRITE_TAC[LE_EXP] THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_char(r:A ring) EXP n` THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `ring_0 r INSERT
    {x:A | x IN ring_carrier r /\ ring_pow r x (q - 1) = ring_1 r}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_INSERT] THEN
    MP_TAC(ISPECL [`r:A ring`; `q - 1`] ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `x:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  SUBGOAL_THEN `q = SUC(q - 1)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]]);;

(* The extensional homomorphisms of a group into an abelian group that are   *)
(* trivial on a set are a subgroup of the group of all functions.            *)

let GROUP_HOMOMORPHISMS_TRIVIAL_SUBGROUP = prove
 (`!(G:A group) (H:B group) n.
        abelian_group H /\ n SUBSET group_carrier G
        ==> {f | group_homomorphism(G,H) f /\
                 f IN EXTENSIONAL(group_carrier G) /\
                 !x. x IN n ==> f x = group_id H}
            subgroup_of product_group (group_carrier G) (\x. H)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET])) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; PRODUCT_GROUP;
              cartesian_product; RESTRICTION_IN_EXTENSIONAL;
              GROUP_HOMOMORPHISM_RESTRICTION] THEN
  REWRITE_TAC[prove(`EXTENSIONAL s (f:A->B) <=> f IN EXTENSIONAL s`,
                    REWRITE_TAC[IN]);
              RESTRICTION_IN_EXTENSIONAL; GROUP_HOMOMORPHISM_TRIVIAL] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    X_GEN_TAC `f:A->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `H:B group`; `f:A->B`;
                   `group_inv (H:B group)`] GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION; o_DEF];
    MAP_EVERY X_GEN_TAC [`f:A->B`; `f':A->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Additive maps on the characters of an abelian group A (the homomorphisms  *)
(* of A into the units of c) with values in a ring R: kap(chi chi') =        *)
(* kap(chi) + kap(chi'), and kap depends only on the values on A. Then       *)
(* kap(chi^n) = n kap(chi).                                                  *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_ADDITIVE_MAP_POW = prove
 (`!(A:B group) (c:C ring) (R:D ring) kap.
        (!chi. group_homomorphism(A,unit_group c) chi
               ==> kap chi IN ring_carrier R) /\
        (!chi chi'. group_homomorphism(A,unit_group c) chi /\
                    group_homomorphism(A,unit_group c) chi'
                    ==> kap (\m. ring_mul c (chi m) (chi' m)) =
                        ring_add R (kap chi) (kap chi')) /\
        (!chi chi'. group_homomorphism(A,unit_group c) chi /\
                    (!m. m IN group_carrier A ==> chi' m = chi m)
                    ==> kap chi' = kap chi)
        ==> !chi. group_homomorphism(A,unit_group c) chi
                  ==> !n. kap (\m. ring_pow c (chi m) n) =
                          ring_mul R (ring_of_num R n) (kap chi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ka") (LABEL_TAC "ke"))) THEN
  X_GEN_TAC `chi:B->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism((A:B group),unit_group (c:C ring)) (\m. ring_1 c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:B group`; `unit_group (c:C ring)`]
      GROUP_HOMOMORPHISM_TRIVIAL) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kap:(B->C)->D) (\m. ring_1 (c:C ring)) = ring_0 (R:D ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r x:D. x IN ring_carrier r /\ x = ring_add r x x ==> x = ring_0 r`) THEN
    CONJ_TAC THENL
     [USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ka" (MP_TAC o SPECL
     [`\m:B. ring_1 (c:C ring)`; `\m:B. ring_1 (c:C ring)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "ke" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kap:(B->C)->D) chi IN ring_carrier R` ASSUME_TAC THENL
   [USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_OF_NUM_0; RING_MUL_LZERO]; ALL_TAC] THEN
  REWRITE_TAC[ring_pow; ring_of_num] THEN
  USE_THEN "ka" (MP_TAC o SPECL
   [`chi:B->C`; `\m:B. ring_pow c ((chi:B->C) m) n`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_POWER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r n x:D. x IN ring_carrier r /\ n IN ring_carrier r
              ==> ring_add r x (ring_mul r n x) =
                  ring_mul r (ring_add r n (ring_1 r)) x`) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

(* If moreover kap(chi o tw) = lam kap(chi) for an endomorphism tw of A that *)
(* is the n2-th power on a set n0, and A is killed by the characteristic p   *)
(* of R, then the character chi o T, T m = tw m + (p - 1) n2 m, is trivial   *)
(* on n0 and kap(chi o T) = (lam + (p - 1) n2) kap(chi).                     *)

let CHARACTER_EIGEN_MAP_SHIFT = prove
 (`!(A:B group) (c:C ring) (R:D ring) tw n0 n2 lam kap.
        field R /\ prime(ring_char R) /\ abelian_group A /\
        (!x. x IN group_carrier A
             ==> group_pow A x (ring_char R) = group_id A) /\
        n0 SUBSET group_carrier A /\
        group_homomorphism(A,A) tw /\
        (!m. m IN n0 ==> tw m = group_pow A m n2) /\
        lam IN ring_carrier R /\
        (!chi. group_homomorphism(A,unit_group c) chi
               ==> kap chi IN ring_carrier R) /\
        (!chi chi'. group_homomorphism(A,unit_group c) chi /\
                    group_homomorphism(A,unit_group c) chi'
                    ==> kap (\m. ring_mul c (chi m) (chi' m)) =
                        ring_add R (kap chi) (kap chi')) /\
        (!chi chi'. group_homomorphism(A,unit_group c) chi /\
                    (!m. m IN group_carrier A ==> chi' m = chi m)
                    ==> kap chi' = kap chi) /\
        (!chi. group_homomorphism(A,unit_group c) chi
               ==> kap (\m. chi(tw m)) = ring_mul R lam (kap chi))
        ==> !chi. group_homomorphism(A,unit_group c) chi
                  ==> group_homomorphism(A,unit_group c)
                       (RESTRICTION (group_carrier A)
                         (\m. chi(group_mul A (tw m)
                                (group_pow A m ((ring_char R - 1) * n2))))) /\
                      (!m. m IN n0
                           ==> RESTRICTION (group_carrier A)
                                (\m. chi(group_mul A (tw m)
                                  (group_pow A m ((ring_char R - 1) * n2))))
                                m = ring_1 c) /\
                      kap (RESTRICTION (group_carrier A)
                         (\m. chi(group_mul A (tw m)
                                (group_pow A m ((ring_char R - 1) * n2))))) =
                      ring_mul R
                       (ring_add R lam
                         (ring_of_num R ((ring_char R - 1) * n2)))
                       (kap chi)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ka")
     (CONJUNCTS_THEN2 (LABEL_TAC "ke") (LABEL_TAC "kt")))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ABBREV_TAC `N = (ring_char(R:D ring) - 1) * n2` THEN
  X_GEN_TAC `chi:B->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(A,A)
      (\m:B. group_mul A (tw m) (group_pow A m N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:B. m IN group_carrier A
          ==> tw m IN group_carrier A /\
              group_pow A m N IN group_carrier A`
  (LABEL_TAC "tc") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_POW] THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(A,unit_group (c:C ring))
      (\m:B. chi(group_mul A (tw m) (group_pow A m N))) /\
    group_homomorphism(A,unit_group c) (\m:B. (chi:B->C)(tw m)) /\
    group_homomorphism(A,unit_group c) (\m:B. ring_pow c ((chi:B->C) m) N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`A:B group`; `A:B group`; `unit_group (c:C ring)`;
        `\m:B. group_mul A (tw m) (group_pow A m N)`; `chi:B->C`]
       GROUP_HOMOMORPHISM_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF];
      MP_TAC(ISPECL
       [`A:B group`; `A:B group`; `unit_group (c:C ring)`;
        `tw:B->B`; `chi:B->C`] GROUP_HOMOMORPHISM_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_POWER THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RESTRICTION];
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(m:B) IN group_carrier A` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GSYM GROUP_POW_ADD] THEN
    SUBGOAL_THEN `n2 + N = ring_char(R:D ring) * n2` SUBST1_TAC THENL
     [EXPAND_TAC "N" THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      SPEC_TAC(`ring_char(R:D ring)`,`p:num`) THEN GEN_TAC THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `p = (p - 1) + 1`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_ID THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(kap:(B->C)->D)
     (\m. ring_mul c ((\m:B. (chi:B->C)(tw m)) m)
                     ((\m:B. ring_pow c ((chi:B->C) m) N) m))` THEN
  CONJ_TAC THENL
   [USE_THEN "ke" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_PRODUCT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`A:B group`; `c:C ring`; `chi:B->C`; `(tw:B->B) m`;
                   `group_pow A (m:B) N`]
      GROUP_HOMOMORPHISM_UNIT_GROUP_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`A:B group`; `unit_group (c:C ring)`; `chi:B->C`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ka" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "kt" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`A:B group`; `c:C ring`; `R:D ring`; `kap:(B->C)->D`]
    CHARACTER_ADDITIVE_MAP_POW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `chi:B->C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(RING_RULE
   `!r l n x:D. l IN ring_carrier r /\ n IN ring_carrier r /\
                x IN ring_carrier r
                ==> ring_add r (ring_mul r l x) (ring_mul r n x) =
                    ring_mul r (ring_add r l n) x`) THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The count. A is a finite abelian group killed by the characteristic p of  *)
(* a field R, n0 a subgroup of index at most q^2, tw and ti endomorphisms of *)
(* A, tw the n2-th power on n0, ti mapping n0 to itself, and lam an element  *)
(* of R with lam^p different from lam and lam^(p^2) = lam. Among more than q *)
(* additive maps kf i of the characters of A into R with                     *)
(* kf(chi o tw) = lam kf(chi) and kf(chi o ti)^p = kf(chi), two agree on the *)
(* characters that are trivial on n0. These characters are a group W of      *)
(* order at most q^2; the values on W lie in a finite subfield of R, because *)
(* a power of chi |-> chi o ti is idempotent on W; and such maps on W are at *)
(* most the square root of the order of W.                                   *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_TWISTED_CHARACTER_MAPS_PIGEONHOLE = prove
 (`!(A:B group) (c:C ring) (R:D ring) tw ti n0 n2 lam q
    (kf:J->(B->C)->D) s.
        field c /\ field R /\ prime(ring_char R) /\
        abelian_group A /\ FINITE(group_carrier A) /\
        (!x. x IN group_carrier A
             ==> group_pow A x (ring_char R) = group_id A) /\
        n0 subgroup_of A /\ CARD(group_carrier A) <= q EXP 2 * CARD n0 /\
        group_homomorphism(A,A) tw /\ group_homomorphism(A,A) ti /\
        (!m. m IN n0 ==> tw m = group_pow A m n2) /\
        (!m. m IN n0 ==> ti m IN n0) /\
        lam IN ring_carrier R /\
        ~(ring_pow R lam (ring_char R) = lam) /\
        ring_pow R lam (ring_char R EXP 2) = lam /\
        FINITE s /\ q < CARD s /\
        (!i chi. i IN s /\ group_homomorphism(A,unit_group c) chi
                 ==> kf i chi IN ring_carrier R) /\
        (!i chi chi'. i IN s /\ group_homomorphism(A,unit_group c) chi /\
                      group_homomorphism(A,unit_group c) chi'
                      ==> kf i (\m. ring_mul c (chi m) (chi' m)) =
                          ring_add R (kf i chi) (kf i chi')) /\
        (!i chi chi'. i IN s /\ group_homomorphism(A,unit_group c) chi /\
                      (!m. m IN group_carrier A ==> chi' m = chi m)
                      ==> kf i chi' = kf i chi) /\
        (!i chi. i IN s /\ group_homomorphism(A,unit_group c) chi
                 ==> kf i (\m. chi(tw m)) = ring_mul R lam (kf i chi)) /\
        (!i chi. i IN s /\ group_homomorphism(A,unit_group c) chi
                 ==> ring_pow R (kf i (\m. chi(ti m))) (ring_char R) =
                     kf i chi)
        ==> ?i j. i IN s /\ j IN s /\ ~(i = j) /\
                  !chi. group_homomorphism(A,unit_group c) chi /\
                        chi IN EXTENSIONAL(group_carrier A) /\
                        (!m. m IN n0 ==> chi m = ring_1 c)
                        ==> kf i chi = kf j chi`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 17 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ka") (CONJUNCTS_THEN2 (LABEL_TAC "ke")
     (CONJUNCTS_THEN2 (LABEL_TAC "kt") (LABEL_TAC "kb"))))) THEN
  ABBREV_TAC `p = ring_char(R:D ring)` THEN
  SUBGOAL_THEN `!m:B. m IN n0 ==> m IN group_carrier A` (LABEL_TAC "n0c")
  THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `Wc = {f | group_homomorphism((A:B group),unit_group (c:C ring)) f /\
              f IN EXTENSIONAL(group_carrier A) /\
              !x. x IN n0 ==> f x = ring_1 c}` THEN
  SUBGOAL_THEN
   `(!f. f IN Wc
         ==> group_homomorphism((A:B group),unit_group (c:C ring)) f /\
             f IN EXTENSIONAL(group_carrier A) /\
             (!x. x IN n0 ==> f x = ring_1 c)) /\
    (!f. group_homomorphism((A:B group),unit_group (c:C ring)) f /\
         f IN EXTENSIONAL(group_carrier A) /\
         (!x. x IN n0 ==> f x = ring_1 c)
         ==> f IN Wc)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wm") (LABEL_TAC "wi")) THENL
   [EXPAND_TAC "Wc" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Wc:(B->C)->bool) subgroup_of
    product_group (group_carrier (A:B group)) (\x. unit_group (c:C ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Wc" THEN
    MP_TAC(ISPECL [`A:B group`; `unit_group (c:C ring)`; `n0:B->bool`]
      GROUP_HOMOMORPHISMS_TRIVIAL_SUBGROUP) THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:B group`; `c:C ring`; `n0:B->bool`]
    CARD_GROUP_HOMOMORPHISMS_UNITS_TRIVIAL_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CARD(Wc:(B->C)->bool) <= q EXP 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`CARD(Wc:(B->C)->bool)`; `q EXP 2`; `CARD(n0:B->bool)`]
      LE_MULT_RCANCEL) THEN
    SUBGOAL_THEN `~(CARD(n0:B->bool) = 0)` ASSUME_TAC THENL
     [SUBGOAL_THEN `FINITE(n0:B->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier (A:B group)` THEN
        ASM_REWRITE_TAC[SUBSET];
        ASM_SIMP_TAC[CARD_EQ_0] THEN
        ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY]];
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = subgroup_generated
         (product_group (group_carrier (A:B group))
                        (\x. unit_group (c:C ring)))
         (Wc:(B->C)->bool)` THEN
  SUBGOAL_THEN `group_carrier (W:(B->C)group) = Wc` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (W:(B->C)group)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
    REWRITE_TAC[ABELIAN_PRODUCT_GROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f g. RESTRICTION (group_carrier (A:B group))
            (\x. ring_mul (c:C ring) (f x) (g x)) =
           group_mul (W:(B->C)group) f g) /\
    RESTRICTION (group_carrier (A:B group)) (\x. ring_1 (c:C ring)) =
    group_id (W:(B->C)group)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wmul") (LABEL_TAC "wid")) THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBGROUP_GENERATED; PRODUCT_GROUP;
                                    UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN Wc /\ g IN Wc ==> group_mul (W:(B->C)group) f g IN Wc`
  (LABEL_TAC "wcl") THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f n. f IN Wc
          ==> group_pow (W:(B->C)group) f n =
              RESTRICTION (group_carrier (A:B group))
                          (\x. ring_pow (c:C ring) (f x) n)`
  (LABEL_TAC "wpow") THENL
   [X_GEN_TAC `f:B->C` THEN ASM_CASES_TAC `(f:B->C) IN Wc` THEN
    ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; ring_pow] THEN
    USE_THEN "wmul" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN Wc ==> group_pow (W:(B->C)group) f p = group_id W`
  (LABEL_TAC "wkill") THENL
   [X_GEN_TAC `f:B->C` THEN DISCH_TAC THEN
    USE_THEN "wpow" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "wid" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `m:B` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_POW_EQ_1 THEN
    EXISTS_TAC `A:B group` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `uu = \chi:B->C. RESTRICTION (group_carrier (A:B group))
                                (\m. chi((tw:B->B) m))` THEN
  ABBREV_TAC
   `fb = \chi:B->C. RESTRICTION (group_carrier (A:B group))
                                (\m. chi((ti:B->B) m))` THEN
  SUBGOAL_THEN
   `!chi. chi IN Wc
          ==> (uu:(B->C)->(B->C)) chi IN Wc /\
              (fb:(B->C)->(B->C)) chi IN Wc /\
              group_homomorphism((A:B group),unit_group (c:C ring))
                (\m. chi((tw:B->B) m)) /\
              group_homomorphism(A,unit_group c) (\m. chi((ti:B->B) m))`
  (LABEL_TAC "uf") THENL
   [X_GEN_TAC `chi:B->C` THEN DISCH_TAC THEN
    USE_THEN "wm" (MP_TAC o SPEC `chi:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism((A:B group),unit_group (c:C ring))
        (\m. (chi:B->C)((tw:B->B) m)) /\
      group_homomorphism(A,unit_group c) (\m. (chi:B->C)((ti:B->B) m))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`A:B group`; `A:B group`; `unit_group (c:C ring)`;
          `tw:B->B`; `chi:B->C`] GROUP_HOMOMORPHISM_COMPOSE);
        MP_TAC(ISPECL
         [`A:B group`; `A:B group`; `unit_group (c:C ring)`;
          `ti:B->B`; `chi:B->C`] GROUP_HOMOMORPHISM_COMPOSE)] THEN
      ASM_REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "wi" MATCH_MP_TAC THEN
    MAP_EVERY EXPAND_TAC ["uu"; "fb"] THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RESTRICTION;
                    RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `m:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`A:B group`; `unit_group (c:C ring)`; `chi:B->C`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW_ONE]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i chi. i IN s /\ chi IN Wc
            ==> (kf:J->(B->C)->D) i chi IN ring_carrier R /\
                kf i ((uu:(B->C)->(B->C)) chi) = ring_mul R lam (kf i chi) /\
                ring_pow R (kf i ((fb:(B->C)->(B->C)) chi)) p = kf i chi /\
                !chi'. chi' IN Wc
                       ==> kf i (group_mul (W:(B->C)group) chi chi') =
                           ring_add R (kf i chi) (kf i chi')`
  (LABEL_TAC "fp") THENL
   [MAP_EVERY X_GEN_TAC [`i:J`; `chi:B->C`] THEN STRIP_TAC THEN
    USE_THEN "wm" (MP_TAC o SPEC `chi:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "uf" (MP_TAC o SPEC `chi:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "kt" (MP_TAC o SPECL [`i:J`; `chi:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "ke" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "uu" THEN SIMP_TAC[RESTRICTION];
      USE_THEN "kb" (MP_TAC o SPECL [`i:J`; `chi:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ke" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "fb" THEN SIMP_TAC[RESTRICTION];
      X_GEN_TAC `chi':B->C` THEN DISCH_TAC THEN
      USE_THEN "wm" (MP_TAC o SPEC `chi':B->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "ka" (MP_TAC o SPECL [`i:J`; `chi:B->C`; `chi':B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "ke" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP_PRODUCT THEN
        ASM_REWRITE_TAC[];
        USE_THEN "wmul" (fun th -> REWRITE_TAC[GSYM th]) THEN
        SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fb:(B->C)->(B->C)`; `Wc:(B->C)->bool`]
    ITER_IDEMPOTENT_POWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cn:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j i chi. i IN s /\ chi IN Wc
              ==> ITER j (fb:(B->C)->(B->C)) chi IN Wc /\
                  ring_pow R ((kf:J->(B->C)->D) i (ITER j fb chi))
                           (p EXP j) = kf i chi`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[ITER; EXP] THEN MATCH_MP_TAC RING_POW_1 THEN
      USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `chi:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:J`; `chi:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ITER; EXP] THEN
    ABBREV_TAC `chj:B->C = ITER j (fb:(B->C)->(B->C)) chi` THEN
    STRIP_TAC THEN
    USE_THEN "uf" (MP_TAC o SPEC `chj:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `chj:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "fp" (MP_TAC o SPECL
     [`i:J`; `(fb:(B->C)->(B->C)) chj`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i chi. i IN s /\ chi IN Wc
            ==> ring_pow R ((kf:J->(B->C)->D) i chi) (p EXP (2 * cn)) =
                kf i chi`
  (LABEL_TAC "fix") THENL
   [MAP_EVERY X_GEN_TAC [`i:J`; `chi:B->C`] THEN STRIP_TAC THEN
    USE_THEN "it" (MP_TAC o SPECL [`cn:num`; `i:J`; `chi:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `chi1:B->C = ITER cn (fb:(B->C)->(B->C)) chi` THEN
    STRIP_TAC THEN
    USE_THEN "it" (MP_TAC o SPECL [`cn:num`; `i:J`; `chi1:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ITER cn (fb:(B->C)->(B->C)) chi1 = chi1` SUBST1_TAC THENL
     [EXPAND_TAC "chi1" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `chi1:B->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `(kf:J->(B->C)->D) i chi = kf i chi1` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MULT_2; EXP_ADD] THEN ASM_SIMP_TAC[GSYM RING_POW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ring_pow R (lam:D) (p EXP (2 * j)) = lam` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; EXP; RING_POW_1]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `2 * SUC j = 2 * j + 2`; EXP_ADD] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `Fx = {x:D | x IN ring_carrier R /\
                ring_pow R x (p EXP (2 * cn)) = x}` THEN
  SUBGOAL_THEN
   `!x:D. x IN Fx <=>
          x IN ring_carrier R /\ ring_pow R x (p EXP (2 * cn)) = x`
  (LABEL_TAC "fxm") THENL
   [EXPAND_TAC "Fx" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:D ring`; `2 * cn`]
    FROBENIUS_POWER_FIXED_FINITE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `field(subring_generated (R:D ring) Fx) /\
    ring_carrier(subring_generated R Fx) = Fx /\
    ring_char(subring_generated R Fx) = p /\
    ring_add (subring_generated R Fx) = ring_add R /\
    ring_mul (subring_generated R Fx) = ring_mul R /\
    ring_pow (subring_generated R Fx) = ring_pow R`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_CHAR_SUBRING_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; FUN_EQ_THM;
                RING_POW_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[subfield_of];
    ALL_TAC] THEN
  ABBREV_TAC `w = subring_generated (R:D ring) Fx` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`W:(B->C)group`; `w:D ring`; `uu:(B->C)->(B->C)`;
    `fb:(B->C)->(B->C)`; `lam:D`]
   FROBENIUS_TWISTED_EIGEN_ADDITIVE_CARD_SQUARE_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN USE_THEN "fxm" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (fun (asl,gl) ->
     let t = rand(lhand(lhand(lhand gl))) in
     ABBREV_TAC (mk_eq(mk_var("tset",type_of t),t)) (asl,gl)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `CARD(tset:((B->C)->D)->bool) <= q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`CARD(tset:((B->C)->D)->bool)`; `q:num`; `2`]
      EXP_MONO_LE) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(tset:((B->C)->D)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:(B->C)->D | IMAGE f Wc SUBSET Fx /\
                     {x | ~(f x = (\x. ARB) x)} SUBSET Wc}` THEN
    ASM_SIMP_TAC[FINITE_RESTRICTED_FUNSPACE] THEN
    EXPAND_TAC "tset" THEN
    USE_THEN "fxm" (fun th ->
      REWRITE_TAC[th; SUBSET; IN_ELIM_THM; FORALL_IN_IMAGE;
                  IN_EXTENSIONAL]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s ==> RESTRICTION Wc ((kf:J->(B->C)->D) i) IN tset`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN EXPAND_TAC "tset" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B->C` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "fxm" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `x:B->C`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:B->C`; `y:B->C`] THEN STRIP_TAC THEN
      USE_THEN "wcl" (MP_TAC o SPECL [`x:B->C`; `y:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `x:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B->C` THEN DISCH_TAC THEN
      USE_THEN "uf" (MP_TAC o SPEC `x:B->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `x:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `x:B->C` THEN DISCH_TAC THEN
      USE_THEN "uf" (MP_TAC o SPEC `x:B->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "fp" (MP_TAC o SPECL [`i:J`; `x:B->C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?i j. i IN s /\ j IN s /\ ~(i:J = j) /\
          RESTRICTION Wc ((kf:J->(B->C)->D) i) = RESTRICTION Wc (kf j)`
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:J` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:J` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `chi:B->C` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(chi:B->C) IN Wc` ASSUME_TAC THENL
     [USE_THEN "wi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `chi:B->C` o check (fun th ->
      is_eq(concl th) && is_comb(lhand(concl th)) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "RESTRICTION")) (lhand(concl th)))) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i:J. RESTRICTION Wc ((kf:J->(B->C)->D) i)`; `s:J->bool`]
   CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`IMAGE (\i:J. RESTRICTION Wc ((kf:J->(B->C)->D) i)) s`;
    `tset:((B->C)->D)->bool`] CARD_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ASM_ARITH_TAC]);;

(* The same maps agree on all characters when lam is not n2: chi o T is     *)
(* trivial on n0 and kf(chi o T) = (lam - n2) kf(chi).                       *)

let FROBENIUS_TWISTED_CHARACTER_MAPS_EQUAL = prove
 (`!(A:B group) (c:C ring) (R:D ring) tw ti n0 n2 lam q
    (kf:J->(B->C)->D) s.
        field c /\ field R /\ prime(ring_char R) /\
        abelian_group A /\ FINITE(group_carrier A) /\
        (!x. x IN group_carrier A
             ==> group_pow A x (ring_char R) = group_id A) /\
        n0 subgroup_of A /\ CARD(group_carrier A) <= q EXP 2 * CARD n0 /\
        group_homomorphism(A,A) tw /\ group_homomorphism(A,A) ti /\
        (!m. m IN n0 ==> tw m = group_pow A m n2) /\
        (!m. m IN n0 ==> ti m IN n0) /\
        lam IN ring_carrier R /\
        ~(ring_pow R lam (ring_char R) = lam) /\
        ring_pow R lam (ring_char R EXP 2) = lam /\
        ~(lam = ring_of_num R n2) /\
        FINITE s /\ q < CARD s /\
        (!i chi. i IN s /\ group_homomorphism(A,unit_group c) chi
                 ==> kf i chi IN ring_carrier R) /\
        (!i chi chi'. i IN s /\ group_homomorphism(A,unit_group c) chi /\
                      group_homomorphism(A,unit_group c) chi'
                      ==> kf i (\m. ring_mul c (chi m) (chi' m)) =
                          ring_add R (kf i chi) (kf i chi')) /\
        (!i chi chi'. i IN s /\ group_homomorphism(A,unit_group c) chi /\
                      (!m. m IN group_carrier A ==> chi' m = chi m)
                      ==> kf i chi' = kf i chi) /\
        (!i chi. i IN s /\ group_homomorphism(A,unit_group c) chi
                 ==> kf i (\m. chi(tw m)) = ring_mul R lam (kf i chi)) /\
        (!i chi. i IN s /\ group_homomorphism(A,unit_group c) chi
                 ==> ring_pow R (kf i (\m. chi(ti m))) (ring_char R) =
                     kf i chi)
        ==> ?i j. i IN s /\ j IN s /\ ~(i = j) /\
                  !chi. group_homomorphism(A,unit_group c) chi
                        ==> kf i chi = kf j chi`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 15 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ne") MP_TAC) THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ka") (CONJUNCTS_THEN2 (LABEL_TAC "ke")
     (CONJUNCTS_THEN2 (LABEL_TAC "kt") (LABEL_TAC "kb"))))) THEN
  MP_TAC(ISPECL
   [`A:B group`; `c:C ring`; `R:D ring`; `tw:B->B`; `ti:B->B`;
    `n0:B->bool`; `n2:num`; `lam:D`; `q:num`; `kf:J->(B->C)->D`;
    `s:J->bool`] FROBENIUS_TWISTED_CHARACTER_MAPS_PIGEONHOLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:J` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:J` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `chi:B->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n0:B->bool) SUBSET group_carrier A` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R lam (ring_of_num R ((ring_char R - 1) * n2)) IN
    ring_carrier R /\
    ~(ring_add R lam (ring_of_num R ((ring_char R - 1) * n2)):D =
      ring_0 R)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_OF_NUM] THEN
    DISCH_TAC THEN REMOVE_THEN "ne" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r l a b:D.
        l IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ ring_add r l b = ring_0 r /\
        ring_add r b a = ring_0 r
        ==> l = a`) THEN
    MAP_EVERY EXISTS_TAC
     [`R:D ring`; `ring_of_num (R:D ring) ((ring_char R - 1) * n2)`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_ADD; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    SPEC_TAC(`ring_char(R:D ring)`,`p:num`) THEN GEN_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(p - 1) * n2 + n2 = p * n2` SUBST1_TAC THENL
     [SUBGOAL_THEN `p = (p - 1) + 1`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; ARITH_TAC];
      MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  ABBREV_TAC `mu:D = ring_add R lam
                       (ring_of_num R ((ring_char R - 1) * n2))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (kf:J->(B->C)->D) i chi IN ring_carrier R /\
            ?chT. group_homomorphism(A,unit_group (c:C ring)) chT /\
                  chT IN EXTENSIONAL(group_carrier A) /\
                  (!m. m IN n0 ==> chT m = ring_1 c) /\
                  (!i. i IN s ==> kf i chT = ring_mul R mu (kf i chi))`
  MP_TAC THENL
   [X_GEN_TAC `i':J` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier (A:B group))
       (\m. (chi:B->C)(group_mul A (tw m)
                (group_pow A m ((ring_char(R:D ring) - 1) * n2))))` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC(MESON[]
     `(!i:J. p i ==> a /\ b /\ c i) /\ (?i. p i)
      ==> a /\ b /\ (!i. p i ==> c i)`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    X_GEN_TAC `i'':J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`A:B group`; `c:C ring`; `R:D ring`; `tw:B->B`; `n0:B->bool`;
      `n2:num`; `lam:D`; `(kf:J->(B->C)->D) i''`]
     CHARACTER_EIGEN_MAP_SHIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
      DISCH_TAC THENL
       [USE_THEN "kc" MATCH_MP_TAC; USE_THEN "ka" MATCH_MP_TAC;
        USE_THEN "ke" MATCH_MP_TAC; USE_THEN "kt" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `chi:B->C`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `i:J` th) THEN MP_TAC(SPEC `j:J` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `chT:B->C` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`R:D ring`; `mu:D`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `i:J` th) THEN MP_TAC(SPEC `j:J` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of the absolute value, the residue of an element of the *)
(* unit ball, and the residue of the leading coefficients of a cocycle z of  *)
(* level l at a character chi (they are all congruent).                      *)
(* ------------------------------------------------------------------------- *)

let padic_residue_field = new_definition
 `padic_residue_field (c:C ring,g:C->real) =
        quotient_ring
         (subring_generated c {x | x IN ring_carrier c /\ g x <= &1})
         {x | x IN ring_carrier c /\ g x < &1}`;;

let padic_residue = new_definition
 `padic_residue (c:C ring,g:C->real) (x:C) =
        ring_coset
         (subring_generated c {x | x IN ring_carrier c /\ g x <= &1})
         {x | x IN ring_carrier c /\ g x < &1} x`;;

let padic_tame_kummer_residue = new_definition
 `padic_tame_kummer_residue
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (z0:C) (l:num) (z:(C->C)->B) (chi:B->C) =
        padic_residue (c,g)
         (@u. padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u)`;;

(* The side conditions of the calculus of the leading coefficients.          *)

let padic_tame_kummer_setting = new_definition
 `padic_tame_kummer_setting
    (p:num,c:C ring,h:((num->int->bool)#(num->int->bool)->bool)->C,
     g:C->real) (e:num) (z0:C) (l:num) (k:K ring)
    (M:B group#(K->B->B)) (ac:(C->C)->B->B) <=>
        padic_tame_context (p,c,h,g) e z0 /\ (p - 1) divides e /\
        ~(l = 0) /\ ~(p divides l) /\ (p - 1) * l <= p * e /\
        field k /\ ring_char k = p /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!x. x IN group_carrier(FST M)
             ==> group_pow (FST M) x p = group_id(FST M)) /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x)`;;

let PADIC_RESIDUE_FIELD = prove
 (`!p (c:C ring) h g e z0.
        padic_tame_context (p,c,h,g) e z0
        ==> field(padic_residue_field (c,g)) /\
            ring_char(padic_residue_field (c,g)) = p /\
            (!x. x IN ring_carrier c /\ g x <= &1
                 ==> padic_residue (c,g) x IN
                     ring_carrier(padic_residue_field (c,g))) /\
            (!x y. x IN ring_carrier c /\ g x <= &1 /\
                   y IN ring_carrier c /\ g y <= &1
                   ==> padic_residue (c,g) (ring_add c x y) =
                       ring_add (padic_residue_field (c,g))
                        (padic_residue (c,g) x) (padic_residue (c,g) y) /\
                       padic_residue (c,g) (ring_mul c x y) =
                       ring_mul (padic_residue_field (c,g))
                        (padic_residue (c,g) x) (padic_residue (c,g) y) /\
                       (padic_residue (c,g) x = padic_residue (c,g) y <=>
                        g(ring_sub c x y) < &1)) /\
            (!x n. x IN ring_carrier c /\ g x <= &1
                   ==> padic_residue (c,g) (ring_pow c x n) =
                       ring_pow (padic_residue_field (c,g))
                        (padic_residue (c,g) x) n) /\
            (!n. padic_residue (c,g) (ring_of_num c n) =
                 ring_of_num (padic_residue_field (c,g)) n) /\
            padic_residue (c,g) (ring_0 c) =
            ring_0 (padic_residue_field (c,g))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [padic_tame_context]) THEN
  DISCH_THEN(fun raw ->
    MP_TAC(ISPECL ptc_ctx PADIC_UNIT_BALL_PLACE) THEN REWRITE_TAC[raw]) THEN
  REWRITE_TAC[padic_residue_field; padic_residue] THEN
  ABBREV_TAC `B = {x:C | x IN ring_carrier c /\ (g:C->real) x <= &1}` THEN
  ABBREV_TAC `mm = {x:C | x IN ring_carrier c /\ (g:C->real) x < &1}` THEN
  SUBGOAL_THEN
   `(!x:C. x IN ring_carrier c /\ (g:C->real) x <= &1 <=> x IN B) /\
    (!(x:C) r. x IN ring_carrier c /\ (g:C->real) x <= &1 /\ r <=>
               x IN B /\ r)`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4; 5; 6; 9; 10]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:C. x IN B ==> x IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(fun hom ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD hom) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL hom) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW hom) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 hom) THEN
    MP_TAC(GEN `x:C` (SPEC `x:C` (MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) hom)))) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                  RING_OF_NUM_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated c (B:C->bool)`; `mm:C->bool`;
                 `x:C`; `y:C`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "mm" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB]);;

(* The facts on a cocycle of level l used throughout.                        *)

let PADIC_TAME_KUMMER_COCYCLES_FACTS = prove
 (`!p (c:C ring) h g z0 l (M:B group#(K->B->B)) ac z.
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac
        ==> z IN crossed_homomorphisms
                   (galois_group(padic_number_field p,c) h) M ac /\
            (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
                 ==> z s IN group_carrier(FST M))`,
  REWRITE_TAC[padic_tame_kummer_cocycles; continuous_crossed_homomorphisms;
              IN_ELIM_THM] THEN
  SIMP_TAC[] THEN SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM]);;

(* Leading coefficients exist, lie in the unit ball, and their residue is    *)
(* the residue of the pair (z,chi).                                          *)

let PADIC_TAME_KUMMER_RESIDUE_COEFFICIENT = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        group_homomorphism(FST M,unit_group c) chi
        ==> (?u. padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u) /\
            (!u. padic_tame_kummer_coefficient (p,c,h,g) z0 l z chi u
                 ==> u IN ring_carrier c /\ g u <= &1 /\
                     padic_tame_kummer_residue (p,c,h,g) z0 l z chi =
                     padic_residue (c,g) u) /\
            padic_tame_kummer_residue (p,c,h,g) z0 l z chi IN
            ring_carrier(padic_residue_field (c,g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [padic_tame_kummer_setting])
   STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_RESIDUE_FIELD) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "rc" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "rh" (el 3 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `z:(C->C)->B`; `chi:B->C`]) PADIC_TAME_KUMMER_COEFFICIENT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[padic_tame_kummer_residue] THEN
  ABBREV_TAC
   `u0 = @u. padic_tame_kummer_coefficient (p,(c:C ring),h,g) z0 l
               (z:(C->C)->B) (chi:B->C) u` THEN
  SUBGOAL_THEN
   `padic_tame_kummer_coefficient (p,(c:C ring),h,g) z0 l
      (z:(C->C)->B) (chi:B->C) u0`
  ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. padic_tame_kummer_coefficient (p,(c:C ring),h,g) z0 l
          (z:(C->C)->B) (chi:B->C) u
        ==> u IN ring_carrier c /\ g u <= &1`
  (LABEL_TAC "ub") THENL
   [SIMP_TAC[padic_tame_kummer_coefficient]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:C` THEN DISCH_TAC THEN
    USE_THEN "ub" (MP_TAC o SPEC `u:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "ub" (MP_TAC o SPEC `u0:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rh" (MP_TAC o SPECL [`u0:C`; `u:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC PADIC_TAME_KUMMER_COEFFICIENT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
      `chi:B->C`] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "rc" MATCH_MP_TAC THEN
    USE_THEN "ub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The calculus of the residues: they depend only on the values of chi on    *)
(* the module, are additive in chi and in z, a scalar moves from z into chi, *)
(* an inertia element sg with sg z0 = a z0 multiplies them by a^l when chi   *)
(* is composed with its twist, a Frobenius fixing z0 raises them to the p-th *)
(* power when chi is replaced by its conjugate, and a cocycle all of whose   *)
(* residues vanish has level l + 1.                                          *)
(* ------------------------------------------------------------------------- *)

let PTKR_SETTING_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [padic_tame_kummer_setting]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_RESIDUE_FIELD) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "rh" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "rp" (el 4 (CONJUNCTS th)));;

let PTKR_USE_TAC z chi =
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; z; chi]) PADIC_TAME_KUMMER_RESIDUE_COEFFICIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

let PTKR_COEFF_TAC z chi u lab =
  PTKR_USE_TAC z chi THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC u)
   (CONJUNCTS_THEN2 (LABEL_TAC lab) ASSUME_TAC)) THEN
  USE_THEN lab (MP_TAC o SPEC u) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let PADIC_TAME_KUMMER_RESIDUE_EQ = prove
 (`!p (c:C ring) h g z0 l (M:B group#(K->B->B)) z chi chi'.
        (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> z s IN group_carrier(FST M)) /\
        (!m. m IN group_carrier(FST M) ==> chi' m = chi m)
        ==> padic_tame_kummer_residue (p,c,h,g) z0 l z chi' =
            padic_tame_kummer_residue (p,c,h,g) z0 l z chi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. padic_tame_kummer_coefficient (p,(c:C ring),h,g) z0 l
          (z:(C->C)->B) (chi':B->C) u <=>
        padic_tame_kummer_coefficient (p,c,h,g) z0 l z (chi:B->C) u`
  (fun th -> REWRITE_TAC[padic_tame_kummer_residue; th]) THEN
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
       `chi':B->C`; `chi:B->C`; `u:C`]) PADIC_TAME_KUMMER_COEFFICIENT_EQ);
    MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
       `chi:B->C`; `chi':B->C`; `u:C`]) PADIC_TAME_KUMMER_COEFFICIENT_EQ)] THEN
  ASM_SIMP_TAC[]);;

let PADIC_TAME_KUMMER_RESIDUE_MUL = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi chi'.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        group_homomorphism(FST M,unit_group c) chi /\
        group_homomorphism(FST M,unit_group c) chi'
        ==> padic_tame_kummer_residue (p,c,h,g) z0 l z
              (\m. ring_mul c (chi m) (chi' m)) =
            ring_add (padic_residue_field (c,g))
             (padic_tame_kummer_residue (p,c,h,g) z0 l z chi)
             (padic_tame_kummer_residue (p,c,h,g) z0 l z chi')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PTKR_SETTING_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  PTKR_COEFF_TAC `z:(C->C)->B` `chi:B->C` `u:C` "c1" THEN
  PTKR_COEFF_TAC `z:(C->C)->B` `chi':B->C` `u':C` "c2" THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(K->B->B))`; `c:C ring`; `chi:B->C`;
                 `chi':B->C`] GROUP_HOMOMORPHISM_UNIT_GROUP_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `chi:B->C`; `chi':B->C`; `u:C`; `u':C`])
    PADIC_TAME_KUMMER_COEFFICIENT_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  PTKR_USE_TAC `z:(C->C)->B`
   `\m:B. ring_mul c ((chi:B->C) m) ((chi':B->C) m)` THEN
  DISCH_THEN(MP_TAC o SPEC `ring_add c (u:C) u'` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "rh" (MP_TAC o SPECL [`u:C`; `u':C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let PADIC_TAME_KUMMER_RESIDUE_ADD = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z z' chi.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        z' IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        group_homomorphism(FST M,unit_group c) chi
        ==> padic_tame_kummer_residue (p,c,h,g) z0 l
              (group_mul
                (FST(product_module
                  (group_carrier(galois_group(padic_number_field p,c) h))
                  (\t. M))) z z') chi =
            ring_add (padic_residue_field (c,g))
             (padic_tame_kummer_residue (p,c,h,g) z0 l z chi)
             (padic_tame_kummer_residue (p,c,h,g) z0 l z' chi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PTKR_SETTING_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
     `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
     `z0:C`; `l:num`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `z:(C->C)->B`] PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
     `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
     `z0:C`; `l:num`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `z':(C->C)->B`] PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  PTKR_COEFF_TAC `z:(C->C)->B` `chi:B->C` `u:C` "c1" THEN
  PTKR_COEFF_TAC `z':(C->C)->B` `chi:B->C` `u':C` "c2" THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`]) (PTF SUBMODULE_PADIC_TAME_KUMMER_COCYCLES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPECL [`z:(C->C)->B`; `z':(C->C)->B`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] IN_SUBGROUP_MUL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `z':(C->C)->B`; `chi:B->C`; `u:C`; `u':C`])
    PADIC_TAME_KUMMER_COEFFICIENT_ADD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  PTKR_USE_TAC
   `group_mul
     (FST(product_module
       (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
       (\t:C->C. (M:B group#(K->B->B))))) z z'` `chi:B->C` THEN
  DISCH_THEN(MP_TAC o SPEC `ring_add c (u:C) u'` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "rh" (MP_TAC o SPECL [`u:C`; `u':C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let PADIC_TAME_KUMMER_RESIDUE_ZERO = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        (!chi. group_homomorphism(FST M,unit_group c) chi
               ==> padic_tame_kummer_residue (p,c,h,g) z0 l z chi =
                   ring_0 (padic_residue_field (c,g)))
        ==> z IN padic_tame_kummer_cocycles (p,c,h,g) z0 (l + 1) M ac`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero"))) THEN
  PTKR_SETTING_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  REWRITE_TAC[padic_tame_kummer_cocycles; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL (ptc_ctx @
      [`z0:C`; `l:num`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`])
      PADIC_TAME_KUMMER_COCYCLES_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`chi:B->C`; `y:C`] THEN STRIP_TAC THEN
  PTKR_COEFF_TAC `z:(C->C)->B` `chi:B->C` `u:C` "c1" THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `chi:B->C`; `u:C`; `y:C`]) PADIC_TAME_KUMMER_COEFFICIENT_SMALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "rh" (MP_TAC o SPECL [`u:C`; `ring_0 c:C`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_RESIDUE_FIELD) THEN
  DISCH_THEN(SUBST1_TAC o el 6 o CONJUNCTS) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "padic_tame_kummer_residue"))
     (lhand(concl th)))) THEN
  USE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let PADIC_TAME_KUMMER_RESIDUE_TWIST = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi sg a
    tw.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        group_homomorphism(FST M,unit_group c) chi /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
        (!m. m IN group_carrier(FST M)
             ==> tw m =
                 SND M (ring_of_int k (cyclotomic_character c p sg))
                  (ac (group_inv (galois_group(padic_number_field p,c) h) sg)
                      m))
        ==> group_homomorphism(FST M,unit_group c) (\m. chi(tw m)) /\
            padic_tame_kummer_residue (p,c,h,g) z0 l z (\m. chi(tw m)) =
            ring_mul (padic_residue_field (c,g))
             (padic_residue (c,g) (ring_pow c a l))
             (padic_tame_kummer_residue (p,c,h,g) z0 l z chi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN PTKR_SETTING_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  PTKR_COEFF_TAC `z:(C->C)->B` `chi:B->C` `u:C` "c1" THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `z:(C->C)->B`; `chi:B->C`; `sg:C->C`; `a:C`; `u:C`;
     `tw:B->B`]) PADIC_TAME_KUMMER_COEFFICIENT_TWIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  PTKR_USE_TAC `z:(C->C)->B` `\m:B. (chi:B->C)(tw m)` THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul c (ring_pow c a l) (u:C)` o
    CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "rh" (MP_TAC o SPECL [`ring_pow c (a:C) l`; `u:C`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `sg:C->C`; `a:C`])
    PADIC_TAME_CHARACTER_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_PADIC_INERTIA_GROUP];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_POW_ONE; REAL_LE_REFL]]);;

let PADIC_TAME_KUMMER_RESIDUE_FROBENIUS = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z chi fr ti.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        group_homomorphism(FST M,unit_group c) chi /\
        fr IN group_carrier(galois_group(padic_number_field p,c) h) /\
        fr z0 = z0 /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (fr y) (ring_pow c y p)) < &1) /\
        (!m. m IN group_carrier(FST M)
             ==> ti m =
                 SND M (ring_of_int k (cyclotomic_character c p
                   (group_inv (galois_group(padic_number_field p,c) h) fr)))
                  (ac fr m))
        ==> group_homomorphism(FST M,unit_group c) (\m. chi(ti m)) /\
            ring_pow (padic_residue_field (c,g))
             (padic_tame_kummer_residue (p,c,h,g) z0 l z (\m. chi(ti m))) p =
            padic_tame_kummer_residue (p,c,h,g) z0 l z chi`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "ti") THEN PTKR_SETTING_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cj))
     ["acl",1; "aid",2; "amul",3]) THEN
  ABBREV_TAC
   `fi = group_inv (galois_group(padic_number_field p,(c:C ring)) h)
                   (fr:C->C)` THEN
  SUBGOAL_THEN
   `(fi:C->C) IN group_carrier(galois_group(padic_number_field p,c) h) /\
    group_inv (galois_group(padic_number_field p,c) h) fi = fr /\
    group_mul (galois_group(padic_number_field p,c) h) fr fi =
    group_id (galois_group(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fi" THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. (fr:C->C)((fi:C->C) x) = x` (LABEL_TAC "ffi") THENL
   [EXPAND_TAC "fi" THEN REWRITE_TAC[GALOIS_GROUP] THEN
    MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `fr:C->C`])
      PADIC_TAME_CONTEXT_GALOIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(M:B group#(K->B->B)))
        ==> (chi:B->C)(ti m) = (fi:C->C)(chi((ac:(C->C)->B->B) fr m))`
  (LABEL_TAC "cti") THENL
   [X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    USE_THEN "ti" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL (ptc_ctx @
      [`e:num`; `z0:C`; `k:K ring`; `M:B group#(K->B->B)`;
       `ac:(C->C)->B->B`; `fi:C->C`;
       `ring_of_int (k:K ring) (cyclotomic_character (c:C ring) p fi)`;
       `chi:B->C`; `m:B`]) PADIC_PLANE_CONJUGATE_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(FST(M:B group#(K->B->B)),unit_group (c:C ring))
      (\m. (chi:B->C)(ti m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `\m:B. (fi:C->C)((chi:B->C)((ac:(C->C)->B->B) fr m))` THEN
    USE_THEN "cti" (fun th -> SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `k:K ring`;
      `M:B group#(K->B->B)`; `ac:(C->C)->B->B`; `chi:B->C`; `fi:C->C`]
     PADIC_TAME_KUMMER_CHARACTER_GALOIS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  PTKR_COEFF_TAC `z:(C->C)->B` `\m:B. (chi:B->C)(ti m)` `u:C` "c1" THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `z:(C->C)->B`; `\m:B. (chi:B->C)(ti m)`; `fr:C->C`;
     `u:C`]) PADIC_TAME_KUMMER_COEFFICIENT_FROBENIUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`z0:C`; `l:num`; `M:B group#(K->B->B)`; `z:(C->C)->B`;
     `\m:B. (fr:C->C)((chi:B->C)
              (ti((ac:(C->C)->B->B) (fi:C->C) m)))`;
     `chi:B->C`; `ring_pow c (u:C) p`])
    PADIC_TAME_KUMMER_COEFFICIENT_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ac:(C->C)->B->B) fi m IN group_carrier(FST(M:B group#(K->B->B)))`
    ASSUME_TAC THENL
     [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cti" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ffi" (fun th -> REWRITE_TAC[th]) THEN AP_TERM_TAC THEN
    USE_THEN "amul" (MP_TAC o SPECL [`fr:C->C`; `fi:C->C`; `m:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "aid" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  PTKR_USE_TAC `z:(C->C)->B` `chi:B->C` THEN
  DISCH_THEN(MP_TAC o SPEC `ring_pow c (u:C) p` o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONV_TAC SYM_CONV THEN USE_THEN "rp" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphisms of a module V over a finite field k that commute with   *)
(* the action of an element s (the fixed points of s on the adjoint module): *)
(* they are all endomorphisms, when s acts by a scalar, or at least the      *)
(* q^2 combinations x id + y s otherwise.                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_ADJOINT_FIXED_CARD = prove
 (`!(k:K ring) (G:X group) (V:B group#(K->B->B)) act s.
        field k /\ FINITE(ring_carrier k) /\
        group_module k G V act /\ s IN group_carrier G /\
        FINITE(group_carrier(FST(hom_module k (V,V)))) /\
        (?v. v IN group_carrier(FST V) /\ ~(v = group_id(FST V)))
        ==> CARD(ring_carrier k) EXP 2 <=
            CARD {m | m IN group_carrier(FST(hom_module k (V,V))) /\
                      hom_module_action G V act act s m = m} \/
            {m | m IN group_carrier(FST(hom_module k (V,V))) /\
                 hom_module_action G V act act s m = m} =
            group_carrier(FST(hom_module k (V,V)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cj))
     ["mod",0; "acl",1; "aadd",4; "asmul",7]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "mod" (LABEL_TAC "smc" o MATCH_MP MODULE_SMUL_GEN) THEN
  USE_THEN "mod" (LABEL_TAC "ones" o MATCH_MP MODULE_1_SMUL_GEN) THEN
  MAP_EVERY (fun (l,th) ->
    MP_TAC(ISPECL [`k:K ring`; `FST(V:B group#(K->B->B))`;
                   `SND(V:B group#(K->B->B))`] th) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC l))
   ["sub",MODULE_SUB_SMUL; "mms",MODULE_MUL_SMUL; "zs",MODULE_0_SMUL] THEN
  SUBGOAL_THEN
   `module_homomorphism (k:K ring) ((V:B group#(K->B->B)),V)
      ((act:X->B->B) s)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `V:B group#(K->B->B)`; `V:B group#(K->B->B)`]
    HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(hom_module k ((V:B group#(K->B->B)),V)))
        ==> (hom_module_action (G:X group) V act act s m = m <=>
             !x. x IN group_carrier(FST V) ==> m(act s x) = act s (m x))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOM_MODULE_ACTION_FIXED THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ad = hom_module (k:K ring) ((V:B group#(K->B->B)),V)` THEN
  DISCH_THEN(LABEL_TAC "fixc") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "adc")
   (CONJUNCTS_THEN2 (LABEL_TAC "adm") (LABEL_TAC "ads")))) THEN
  ASM_CASES_TAC
   `?lam. lam IN ring_carrier k /\
          !v. v IN group_carrier(FST(V:B group#(K->B->B)))
              ==> (act:X->B->B) s v = SND V lam v`
  THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `lam:K` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:B->B` THEN
    ASM_CASES_TAC
     `(m:B->B) IN group_carrier(FST(ad:(B->B)group#(K->(B->B)->(B->B))))` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fixc" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th =
      `(m:B->B) IN
       group_carrier(FST(ad:(B->B)group#(K->(B->B)->(B->B))))`)) THEN
    USE_THEN "adc" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) ASSUME_TAC) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISJ1_TAC THEN
  ABBREV_TAC
   `I0 = RESTRICTION (group_carrier(FST(V:B group#(K->B->B)))) (\v:B. v)` THEN
  ABBREV_TAC
   `A0 = RESTRICTION (group_carrier(FST(V:B group#(K->B->B))))
                     ((act:X->B->B) s)` THEN
  SUBGOAL_THEN
   `(I0:B->B) IN group_carrier(FST(ad:(B->B)group#(K->(B->B)->(B->B)))) /\
    (A0:B->B) IN group_carrier(FST ad)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "adc" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    MAP_EVERY EXPAND_TAC ["I0"; "A0"] THEN
    USE_THEN "mod" (fun th ->
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; MODULE_HOMOMORPHISM_ID;
                      MATCH_MP MODULE_HOMOMORPHISM_RESTRICTION_GEN th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `pm = \pr:K#K.
           group_mul (FST(ad:(B->B)group#(K->(B->B)->(B->B))))
            (SND ad (FST pr) (I0:B->B)) (SND ad (SND pr) (A0:B->B))` THEN
  SUBGOAL_THEN
   `!x y v. v IN group_carrier(FST(V:B group#(K->B->B)))
            ==> (pm:K#K->B->B) (x,y) v =
                group_mul (FST V) (SND V x v) (SND V y ((act:X->B->B) s v))`
  (LABEL_TAC "pv") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "pm" THEN REWRITE_TAC[FST; SND] THEN
    USE_THEN "adm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ads" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXPAND_TAC ["I0"; "A0"] THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> (pm:K#K->B->B) (x,y) IN
              {m | m IN group_carrier
                          (FST(ad:(B->B)group#(K->(B->B)->(B->B)))) /\
                   hom_module_action (G:X group) (V:B group#(K->B->B))
                     act act s m = m}`
  (LABEL_TAC "pk") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(pm:K#K->B->B) (x,y) IN
      group_carrier(FST(ad:(B->B)group#(K->(B->B)->(B->B))))`
    ASSUME_TAC THENL
     [EXPAND_TAC "pm" THEN REWRITE_TAC[FST; SND] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_SMT_TAC[MODULE_SMUL_GEN];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "fixc" (fun th -> ASM_SIMP_TAC[th]) THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:X->B->B) s v IN group_carrier(FST(V:B group#(K->B->B))) /\
      act s (act s v) IN group_carrier(FST V) /\
      SND V (x:K) v IN group_carrier(FST V) /\
      SND V (y:K) (act s v) IN group_carrier(FST V)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT(FIRST
       [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "smc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);
      ALL_TAC] THEN
    USE_THEN "pv" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "aadd" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "asmul" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!pr pr'. pr IN (ring_carrier k) CROSS (ring_carrier k) /\
             pr' IN (ring_carrier k) CROSS (ring_carrier k) /\
             (pm:K#K->B->B) pr = pm pr'
             ==> pr = pr'`
  (LABEL_TAC "inj") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `y:K`; `x':K`; `y':K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!v. v IN group_carrier(FST(V:B group#(K->B->B)))
          ==> SND V (ring_sub k y y') ((act:X->B->B) s v) =
              SND V (ring_sub k x' x) v`
    (LABEL_TAC "eqv") THENL
     [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(act:X->B->B) s v IN group_carrier(FST(V:B group#(K->B->B)))`
      ASSUME_TAC THENL
       [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `SND V (x:K) v IN group_carrier(FST(V:B group#(K->B->B))) /\
        SND V (x':K) v IN group_carrier(FST V) /\
        SND V (y:K) ((act:X->B->B) s v) IN group_carrier(FST V) /\
        SND V (y':K) (act s v) IN group_carrier(FST V)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN USE_THEN "smc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "sub" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `v:B` o check (fun th ->
        is_eq(concl th) && is_comb(lhand(concl th)) &&
        rator(lhand(concl th)) = `pm:K#K->B->B`)) THEN
      USE_THEN "pv" (fun th -> ASM_SIMP_TAC[th]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "sub" (K ALL_TAC) THEN
    ASM_CASES_TAC `y:K = y'` THENL
     [ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `x:K = x'` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(act:X->B->B) s v0 IN group_carrier(FST(V:B group#(K->B->B)))`
      ASSUME_TAC THENL
       [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `FST(V:B group#(K->B->B))`; `SND(V:B group#(K->B->B))`;
        `ring_sub k (x':K) x`; `v0:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
      REMOVE_THEN "eqv" (MP_TAC o SPEC `v0:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[RING_SUB_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_exists(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    ABBREV_TAC `d:K = ring_sub k y y'` THEN
    SUBGOAL_THEN `(d:K) IN ring_carrier k /\ ~(d = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_inv k d) (ring_sub k (x':K) x)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB] THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:X->B->B) s v IN group_carrier(FST(V:B group#(K->B->B)))`
    ASSUME_TAC THENL
     [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "eqv" (MP_TAC o SPEC `v:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REMOVE_THEN "mms" (fun mms ->
      MP_TAC(SPECL [`ring_inv k (d:K)`; `d:K`; `(act:X->B->B) s v`] mms) THEN
      MP_TAC(SPECL [`ring_inv k (d:K)`; `ring_sub k (x':K) x`; `v:B`]
        mms)) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; FIELD_MUL_LINV] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REMOVE_THEN "adc" (K ALL_TAC) THEN
  SUBGOAL_THEN `FINITE((ring_carrier (k:K ring)) CROSS (ring_carrier k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  REMOVE_THEN "inj" (fun th ->
    MP_TAC(ISPECL
     [`pm:K#K->B->B`; `(ring_carrier (k:K ring)) CROSS (ring_carrier k)`]
     CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CARD_CROSS] THEN REWRITE_TAC[GSYM EXP_2] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    USE_THEN "pk" (fun th -> SIMP_TAC[th]);
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `group_carrier(FST(ad:(B->B)group#(K->(B->B)->(B->B))))` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* What an inertia element sg whose tame character has order e fixes in a    *)
(* module on which the tame group acts trivially is fixed by the whole       *)
(* inertia group. The arithmetic of the critical level.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_POW_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x n.
        group_module r G M act /\ s IN group_carrier G /\
        x IN group_carrier(FST M) /\ act s x = x
        ==> act (group_pow G s n) x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[group_pow; GROUP_POW]);;

let PADIC_INERTIA_GROUP_FIXED = prove
 (`!p (c:C ring) h g e z0 (k:K ring) (M:B group#(K->B->B)) ac sg a m t.
        padic_tame_context (p,c,h,g) e z0 /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ ring_order c a = e /\
        sg z0 = ring_mul c a z0 /\
        m IN group_carrier(FST M) /\ ac sg m = m /\
        t IN padic_inertia_group (p,c,h,g)
        ==> ac t m = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `sg:C->C`; `a:C`; `t:C->C`])
    PADIC_INERTIA_GROUP_POW_TAME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:C->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h) /\
    (u:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_PADIC_INERTIA_GROUP; IN_PADIC_TAME_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_POW]) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
    `M:B group#(K->B->B)`; `ac:(C->C)->B->B`; `sg:C->C`; `m:B`; `j:num`]
   GROUP_MODULE_POW_FIXED) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_CRITICAL_ARITH = prove
 (`!p. prime p /\ ~(p = 2)
       ==> ~((2 * p == 2) (mod (p EXP 2 - 1))) /\
           ~((2 == p + 1) (mod (p EXP 2 - 1))) /\
           p EXP 2 + 1 = (p EXP 2 - 1) + 2 /\
           p EXP 2 = (p EXP 2 - 1) + 1 /\
           ~(p EXP 2 + 1 = 0) /\ ~(p divides (p EXP 2 + 1)) /\
           (p - 1) * (p EXP 2 + 1) <= p * (p EXP 2 - 1) /\
           (p EXP 2 + 1) + 1 = p EXP 2 + 2`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 * p <= p EXP 2` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2; LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`2 * p`; `2`; `p EXP 2 - 1`] CONG_LT) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` MP_TAC) THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `d':num` SUBST1_TAC)
     (SPEC `d:num` num_CASES) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`2`; `p + 1`; `p EXP 2 - 1`] CONG_LT) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` MP_TAC) THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p EXP 2`; `1`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[DIVIDES_ONE; EXP_2] THEN
    MATCH_MP_TAC(TAUT `a /\ ~b ==> ~(a ==> b)`) THEN CONJ_TAC THENL
     [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ASM_MESON_TAC[PRIME_1]];
    MATCH_MP_TAC PADIC_TAME_TOP_ARITH THEN ASM_ARITH_TAC;
    ARITH_TAC]);;

(* The fixed points of sg are stable under the scalar multiples of the       *)
(* elements of the Galois group: they are the fixed points of the inertia    *)
(* group, which is normal.                                                   *)

let PADIC_INERTIA_FIXED_POINTS_STABLE = prove
 (`!p (c:C ring) h g e z0 (k:K ring) (M:B group#(K->B->B)) ac sg a s d m.
        padic_tame_context (p,c,h,g) e z0 /\
        group_module k (galois_group(padic_number_field p,c) h) M ac /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST M)
               ==> ac t x = x) /\
        sg IN padic_inertia_group (p,c,h,g) /\
        a IN ring_carrier c /\ ring_order c a = e /\
        sg z0 = ring_mul c a z0 /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        d IN ring_carrier k /\
        m IN group_carrier(FST M) /\ ac sg m = m
        ==> SND M d (ac s m) IN group_carrier(FST M) /\
            ac sg (SND M d (ac s m)) = SND M d (ac s m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cj))
     ["mod",0; "acl",1; "amul",3; "asmul",7]) THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_PADIC_INERTIA_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ac:(C->C)->B->B) s m IN group_carrier(FST(M:B group#(K->B->B)))`
  ASSUME_TAC THENL
   [USE_THEN "acl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
  USE_THEN "asmul" (fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @ [`e:num`; `z0:C`; `s:C->C`; `sg:C->C`])
    PADIC_INERTIA_GROUP_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = group_mul (galois_group(padic_number_field p,(c:C ring)) h)
         (group_inv (galois_group(padic_number_field p,c) h) s)
         (group_mul (galois_group(padic_number_field p,c) h) sg (s:C->C))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c) h) /\
    group_mul (galois_group(padic_number_field p,c) h) sg s =
    group_mul (galois_group(padic_number_field p,c) h) s t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `k:K ring`; `M:B group#(K->B->B)`; `ac:(C->C)->B->B`;
     `sg:C->C`; `a:C`; `m:B`; `t:C->C`]) PADIC_INERTIA_GROUP_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "amul" (fun th ->
    MP_TAC(SPECL [`sg:C->C`; `s:C->C`; `m:B`] th) THEN
    MP_TAC(SPECL [`s:C->C`; `t:C->C`; `m:B`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* The residue lam of a^(p^2+1) = a^2, for a of order p^2 - 1: it is not     *)
(* fixed by the Frobenius, it is fixed by its square, and it is not the      *)
(* residue of a number congruent to a^(p+1).                                 *)

let PADIC_CRITICAL_EIGENVALUE = prove
 (`!p (c:C ring) h g z0 a n2.
        padic_tame_context (p,c,h,g) (p EXP 2 - 1) z0 /\ ~(p = 2) /\
        a IN ring_carrier c /\ ring_order c a = p EXP 2 - 1 /\
        g(ring_sub c (ring_of_num c n2) (ring_pow c a (p + 1))) < &1
        ==> padic_residue (c,g) (ring_pow c a (p EXP 2 + 1)) IN
            ring_carrier(padic_residue_field (c,g)) /\
            ~(ring_pow (padic_residue_field (c,g))
                (padic_residue (c,g) (ring_pow c a (p EXP 2 + 1))) p =
              padic_residue (c,g) (ring_pow c a (p EXP 2 + 1))) /\
            ring_pow (padic_residue_field (c,g))
              (padic_residue (c,g) (ring_pow c a (p EXP 2 + 1)))
              (p EXP 2) =
            padic_residue (c,g) (ring_pow c a (p EXP 2 + 1)) /\
            ~(padic_residue (c,g) (ring_pow c a (p EXP 2 + 1)) =
              ring_of_num (padic_residue_field (c,g)) n2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(SPEC `p:num` PADIC_CRITICAL_ARITH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1] THEN
    LABEL_TAC "e2" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "e1" (el 3 (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  SUBGOAL_THEN `~(p EXP 2 - 1 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (a:C) (p EXP 2 - 1) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_pow c (a:C) j IN ring_carrier c /\
        (g:C->real)(ring_pow c a j) <= &1 /\
        ring_pow c (ring_pow c a j) (p EXP 2 - 1) = ring_1 c`
  (LABEL_TAC "aj") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(g:C->real) a = &1`
       (fun th -> REWRITE_TAC[th; REAL_POW_ONE; REAL_LE_REFL]) THEN
      MP_TAC(SPECL [`(g:C->real) a`; `p EXP 2 - 1`] REAL_POW_EQ_1_IMP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `a:C`; `p EXP 2 - 1`]
          ABSOLUTE_VALUE_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `a:C`] ABSOLUTE_VALUE_POS) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (a:C) (p EXP 2 + 1) = ring_pow c a 2 /\
    ring_pow c a (p EXP 2) = a`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [REMOVE_THEN "e2" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
    REMOVE_THEN "e1" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_LID; RING_POW];
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["e2"; "e1"]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_RESIDUE_FIELD) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "rc" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "rh" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "rp" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "rn" (el 5 (CONJUNCTS th))) THEN
  REMOVE_THEN "rp" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "rn" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `!i j. ring_pow c (a:C) i = ring_pow c a j <=>
          (i == j) (mod (p EXP 2 - 1))`
  (LABEL_TAC "eqg") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `a:C`; `i:num`; `j:num`] RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y i j. x = ring_pow c (a:C) i /\ y IN ring_carrier c /\
              (g:C->real) y <= &1 /\
              g(ring_sub c y (ring_pow c a j)) < &1 /\
              padic_residue (c,g) x = padic_residue (c,g) y
              ==> (i == j) (mod (p EXP 2 - 1))`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhand(concl th)))) THEN
    USE_THEN "eqg" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC(PTB PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE) THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `p EXP 2 - 1`; `p EXP 2 - 1`; `p EXP 2 - 1`; `z0:C`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `padic_residue (c,g) (ring_pow c (a:C) i) =
      padic_residue (c,g) (ring_pow c a j)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "rh" (MP_TAC o SPECL [`y:C`; `ring_pow c (a:C) j`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "rh" (MP_TAC o SPECL
       [`ring_pow c (a:C) i`; `ring_pow c (a:C) j`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "eqg" (K ALL_TAC) THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "inj" (MP_TAC o SPECL
     [`ring_pow c (ring_pow c (a:C) 2) p`; `ring_pow c (a:C) 2`;
      `2 * p`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[RING_POW_POW; RING_POW] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    DISCH_TAC THEN
    USE_THEN "inj" (MP_TAC o SPECL
     [`ring_pow c (a:C) 2`; `ring_of_num c n2:C`; `2`; `p + 1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM THEN
    ASM_REWRITE_TAC[]]);;

(* A number congruent to a^(p+1), for a of order p^2 - 1: the residue of     *)
(* a^(p+1) is fixed by the Frobenius.                                        *)

let PADIC_CRITICAL_NUMBER = prove
 (`!p (c:C ring) h g z0 a.
        padic_tame_context (p,c,h,g) (p EXP 2 - 1) z0 /\
        a IN ring_carrier c /\ ring_order c a = p EXP 2 - 1
        ==> ?n. g(ring_sub c (ring_of_num c n) (ring_pow c a (p + 1))) < &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  SUBGOAL_THEN `~(p EXP 2 - 1 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (a:C) (p EXP 2 - 1) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) a = &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(g:C->real) a`; `p EXP 2 - 1`] REAL_POW_EQ_1_IMP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `a:C`; `p EXP 2 - 1`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `a:C`] ABSOLUTE_VALUE_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC PADIC_UNIT_BALL_FROBENIUS_FIXED_NUM THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `p EXP 2 - 1`; `z0:C`] THEN
  ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; REAL_POW_ONE; REAL_LE_REFL;
               RING_POW_POW] THEN
  SUBGOAL_THEN `(p + 1) * p = (p EXP 2 - 1) + (p + 1)` SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[EXP_2; RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `1 <= p * p` MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `2 * 2 <= n ==> 1 <= n`) THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_LID; RING_POW; RING_MUL;
               RING_SUB_REFL] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC);;

(* The scalar multiples of the elements of the group are endomorphisms of    *)
(* the additive group of a module with an action, and the fixed points of an *)
(* element are a subgroup.                                                   *)

let GROUP_MODULE_SCALED_ACTION_HOMOMORPHISM = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s d.
        group_module r G M act /\ s IN group_carrier G /\
        d IN ring_carrier r
        ==> group_homomorphism(FST M,FST M) (\m. SND M d (act s m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
    `FST(M:B group#(A->B->B))`; `(act:K->B->B) s`;
    `SND(M:B group#(A->B->B)) d`] GROUP_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[PAIR]]);;

let GROUP_MODULE_FIXED_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\ s IN group_carrier G
        ==> {m | m IN group_carrier(FST M) /\ act s m = m}
            subgroup_of FST M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL]);;

(* Two cocycles of level l with the same residues differ by a cocycle of     *)
(* level l + 1.                                                              *)

let PADIC_TAME_KUMMER_RESIDUE_EQ_LEVEL = prove
 (`!p (c:C ring) h g e z0 l (k:K ring) (M:B group#(K->B->B)) ac z z'.
        padic_tame_kummer_setting (p,c,h,g) e z0 l k M ac /\
        z IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        z' IN padic_tame_kummer_cocycles (p,c,h,g) z0 l M ac /\
        (!chi. group_homomorphism(FST M,unit_group c) chi
               ==> padic_tame_kummer_residue (p,c,h,g) z0 l z chi =
                   padic_tame_kummer_residue (p,c,h,g) z0 l z' chi)
        ==> group_div
             (FST(product_module
               (group_carrier(galois_group(padic_number_field p,c) h))
               (\t. M))) z z' IN
            padic_tame_kummer_cocycles (p,c,h,g) z0 (l + 1) M ac`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [padic_tame_kummer_setting]) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`]) (PTF SUBMODULE_PADIC_TAME_KUMMER_COCYCLES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `P = product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\t:C->C. (M:B group#(K->B->B)))` THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `abelian_group(FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))`;
      `SND(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))`]
     MODULE_IMP_ABELIAN_GROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "P" THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP GROUP_MODULE_ACTION th)]);
    ALL_TAC] THEN
  ABBREV_TAC
   `zd = group_div
          (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B))))
          (z:(C->C)->B) z'` THEN
  SUBGOAL_THEN
   `(z:(C->C)->B) IN
    group_carrier(FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B)))) /\
    z' IN group_carrier(FST P) /\
    zd IN padic_tame_kummer_cocycles (p,(c:C ring),h,g) z0 l
            (M:B group#(K->B->B)) ac`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET];
      ASM_SMT_TAC[subgroup_of; SUBSET];
      EXPAND_TAC "zd" THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(P:((C->C)->B)group#(K->((C->C)->B)->((C->C)->B))))
              z' zd = (z:(C->C)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "zd" THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PADIC_TAME_KUMMER_RESIDUE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `k:K ring`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `chi:B->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `z':(C->C)->B`; `zd:(C->C)->B`; `chi:B->C`])
    PADIC_TAME_KUMMER_RESIDUE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "eq" (MP_TAC o SPEC `chi:B->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `z':(C->C)->B`; `chi:B->C`])
    PADIC_TAME_KUMMER_RESIDUE_COEFFICIENT) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`e:num`; `z0:C`; `l:num`; `k:K ring`; `M:B group#(K->B->B)`;
     `ac:(C->C)->B->B`; `zd:(C->C)->B`; `chi:B->C`])
    PADIC_TAME_KUMMER_RESIDUE_COEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(CONJUNCT2(CONJUNCT2 th2)) THEN MP_TAC th1)) THEN
  SPEC_TAC(`padic_tame_kummer_residue (p,(c:C ring),h,g) z0 l
              (zd:(C->C)->B) (chi:B->C)`,`x:C->bool`) THEN
  SPEC_TAC(`padic_tame_kummer_residue (p,(c:C ring),h,g) z0 l
              (z':(C->C)->B) (chi:B->C)`,`y:C->bool`) THEN
  SPEC_TAC(`padic_residue_field ((c:C ring),(g:C->real))`,
           `R:(C->bool)ring`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r x y:D. x IN ring_carrier r /\ y IN ring_carrier r /\
              y = ring_add r y x ==> x = ring_0 r`) THEN
  EXISTS_TAC `y:C->bool` THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The critical level p^2 + 1. For the q^2 combinations x z1 + y z2 of two   *)
(* cocycles of that level the residues are maps on the characters of ad V    *)
(* that are eigenvectors of the twist of sg for lam = the residue of a^2 and *)
(* are twisted by the Frobenius; the fixed points of sg on ad V have index   *)
(* at most q^2; so two combinations have the same residues, and their        *)
(* difference has level p^2 + 2.                                             *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_KUMMER_COCYCLES_CRITICAL_GEN = prove
 (`!p (c:C ring) h g (k:K ring) act z0 z1 z2.
        padic_tame_context (p,c,h,g) (p EXP 2 - 1) z0 /\ ~(p = 2) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_det k (free_module k {i:num | i < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        (!t x. t IN padic_tame_group (p,c,h,g) z0 /\
               x IN group_carrier(FST(free_module k {i:num | i < 2}))
               ==> act t x = x) /\
        (!sg a n. sg IN padic_inertia_group (p,c,h,g) /\
                  a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
                  g(ring_sub c (ring_of_num c n) (ring_pow c a (p + 1))) < &1
                  ==> module_det k (free_module k {i:num | i < 2})
                        (act sg) = ring_of_num k n) /\
        z1 IN padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + 1)
               (hom_module k (free_module k {i:num | i < 2},
                              free_module k {i:num | i < 2}))
               (hom_module_action (galois_group(padic_number_field p,c) h)
                  (free_module k {i:num | i < 2}) act act) /\
        z2 IN padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + 1)
               (hom_module k (free_module k {i:num | i < 2},
                              free_module k {i:num | i < 2}))
               (hom_module_action (galois_group(padic_number_field p,c) h)
                  (free_module k {i:num | i < 2}) act act)
        ==> ?c1 c2.
              c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
              ~(c1 = ring_0 k /\ c2 = ring_0 k) /\
              group_mul
               (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\t. hom_module k (free_module k {i:num | i < 2},
                                    free_module k {i:num | i < 2}))))
               (SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\t. hom_module k (free_module k {i:num | i < 2},
                                    free_module k {i:num | i < 2})))
                   c1 z1)
               (SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\t. hom_module k (free_module k {i:num | i < 2},
                                    free_module k {i:num | i < 2})))
                   c2 z2) IN
              padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + 2)
               (hom_module k (free_module k {i:num | i < 2},
                              free_module k {i:num | i < 2}))
               (hom_module_action (galois_group(padic_number_field p,c) h)
                  (free_module k {i:num | i < 2}) act act)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "det") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tame") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dt") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  MP_TAC(SPEC `p:num` PADIC_CRITICAL_ARITH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [4; 5; 6] THEN
    LABEL_TAC "l1" (el 7 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(p EXP 2 - 1 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0]; ALL_TAC] THEN
  ABBREV_TAC `q = CARD(ring_carrier(k:K ring))` THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:K ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_0 (k:K ring) = ring_1 k)` ASSUME_TAC THENL
     [MATCH_MP_TAC(MESON[] `~(a:K = b) ==> ~(b = a)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{ring_0 (k:K ring),ring_1 k}`; `ring_carrier(k:K ring)`]
      CARD_SUBSET) THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1; CARD_CLAUSES;
                 FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k (galois_group(padic_number_field p,(c:C ring)) h)
      (free_module k {i:num | i < 2}) (act:(C->C)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2})) /\
        ~(v = group_id(FST(free_module k {i:num | i < 2})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 MODULE_DIMENSION_FREE_MODULE; FINITE_NUMSEG_LT;
                 CARD_NUMSEG_LT] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `~(s SUBSET {a:num->K}) ==> ?v. v IN s /\ ~(v = a)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`;
      `{group_id(FST(free_module (k:K ring) {i:num | i < 2}))}`]
     CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING; EXP_2; NOT_LE] THEN
    MATCH_MP_TAC(ARITH_RULE `2 * 2 <= n ==> 1 < n`) THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `k:K ring`; `act:(C->C)->(num->K)->num->K`])
    PADIC_PLANE_ADJOINT_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
    `free_module (k:K ring) {i:num | i < 2}`;
    `act:(C->C)->(num->K)->num->K`] GROUP_MODULE_ADJOINT_FIXED_CARD) THEN
  ABBREV_TAC
   `ad = hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2})` THEN
  ABBREV_TAC
   `Ad = hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
           (free_module (k:K ring) {i:num | i < 2}) act act` THEN
  DISCH_THEN(LABEL_TAC "plane") THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [1; 2; 3; 4; 5]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th ->
      free_in `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`
              (concl th) && not(is_forall(concl th)))) THEN
  SUBGOAL_THEN
   `abelian_group(FST(ad:((num->K)->num->K)group#
                         (K->((num->K)->num->K)->(num->K)->num->K)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`]
   CARD_MODULE_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `padic_tame_kummer_setting (p,(c:C ring),h,g) (p EXP 2 - 1) z0
      (p EXP 2 + 1) (k:K ring)
      (ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K))
      (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[padic_tame_kummer_setting]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `p EXP 2 - 1`])
    PADIC_PRIMITIVE_ROOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow c (a:C) (p EXP 2 - 1) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`; `a:C`])
    (PTF PADIC_TAME_CHARACTER_ONTO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(sg:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_PADIC_INERTIA_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `z0:C`; `a:C`] PADIC_CRITICAL_NUMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
  USE_THEN "dt" (MP_TAC o SPECL [`sg:C->C`; `a:C`; `n2:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "det" (MP_TAC o SPEC `sg:C->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["dt"; "det"; "tame"] THEN
  MP_TAC(ISPECL (ptc_ctx @ [`p EXP 2 - 1`; `z0:C`])
    (PTF PADIC_TAME_FROBENIUS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fr:C->C` (fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 3])) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `z0:C`; `a:C`; `n2:num`] PADIC_CRITICAL_EIGENVALUE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_RESIDUE_FIELD) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1]) THEN
  ABBREV_TAC `R = padic_residue_field ((c:C ring),(g:C->real))` THEN
  ABBREV_TAC
   `lam = padic_residue ((c:C ring),(g:C->real))
            (ring_pow c a (p EXP 2 + 1))` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `d2 = ring_of_int (k:K ring)
          (cyclotomic_character (c:C ring) p
            (group_inv (galois_group(padic_number_field p,c) h) fr))` THEN
  SUBGOAL_THEN `(d2:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "d2" THEN REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC
   `tw = \m:(num->K)->num->K.
           SND(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (ring_of_num k n2)
              ((Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)
                 (group_inv (galois_group(padic_number_field p,(c:C ring)) h)
                            sg) m)` THEN
  ABBREV_TAC
   `ti = \m:(num->K)->num->K.
           SND(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (d2:K)
              ((Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) fr m)` THEN
  ABBREV_TAC
   `K0 = {m | m IN group_carrier
                    (FST(ad:((num->K)->num->K)group#
                            (K->((num->K)->num->K)->(num->K)->num->K))) /\
              (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) sg m = m}` THEN
  SUBGOAL_THEN
   `!m. m IN K0 <=>
        m IN group_carrier
              (FST(ad:((num->K)->num->K)group#
                      (K->((num->K)->num->K)->(num->K)->num->K))) /\
        (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) sg m = m`
  (LABEL_TAC "k0") THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (galois_group(padic_number_field p,(c:C ring)) h) sg IN
    group_carrier(galois_group(padic_number_field p,c) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ad:((num->K)->num->K)group#
             (K->((num->K)->num->K)->(num->K)->num->K)),FST ad)
     (tw:((num->K)->num->K)->(num->K)->num->K) /\
    group_homomorphism (FST ad,FST ad)
     (ti:((num->K)->num->K)->(num->K)->num->K)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tw"; "ti"] THEN CONJ_TAC THEN
    MATCH_MP_TAC GROUP_MODULE_SCALED_ACTION_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(K0:((num->K)->num->K)->bool) subgroup_of
    FST(ad:((num->K)->num->K)group#
           (K->((num->K)->num->K)->(num->K)->num->K))`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC GROUP_MODULE_FIXED_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier
          (FST(ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K)))) <=
    q EXP 2 * CARD(K0:((num->K)->num->K)->bool)`
  ASSUME_TAC THENL
   [REMOVE_THEN "plane" (MP_TAC o SPEC `sg:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `q EXP 4 = q EXP 2 * q EXP 2` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[LE_MULT_LCANCEL];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[LE_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. m IN K0
         ==> (tw:((num->K)->num->K)->(num->K)->num->K) m =
             group_pow
              (FST(ad:((num->K)->num->K)group#
                      (K->((num->K)->num->K)->(num->K)->num->K))) m n2) /\
    (!m. m IN K0
         ==> (ti:((num->K)->num->K)->(num->K)->num->K) m IN K0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
    X_GEN_TAC `m:(num->K)->num->K` THEN STRIP_TAC THENL
     [EXPAND_TAC "tw" THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `k:K ring`;
         `ad:((num->K)->num->K)group#
             (K->((num->K)->num->K)->(num->K)->num->K)`;
         `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
         `sg:C->C`; `a:C`; `m:(num->K)->num->K`;
         `group_inv (galois_group(padic_number_field p,(c:C ring)) h)
                    (sg:C->C)`]) PADIC_INERTIA_GROUP_FIXED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC PADIC_INERTIA_GROUP_SUBGROUP THEN
        MAP_EVERY EXISTS_TAC [`p EXP 2 - 1`; `z0:C`] THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`;
        `FST(ad:((num->K)->num->K)group#
                (K->((num->K)->num->K)->(num->K)->num->K))`;
        `SND(ad:((num->K)->num->K)group#
                (K->((num->K)->num->K)->(num->K)->num->K))`]
       MODULE_OF_NUM_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "ti" THEN
      MATCH_MP_TAC PADIC_INERTIA_FIXED_POINTS_STABLE THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
        `p EXP 2 - 1`; `z0:C`; `k:K ring`; `a:C`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `p EXP 2 + 1`; `k:K ring`;
     `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`;
     `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`])
    (PTF SUBMODULE_PADIC_TAME_KUMMER_COCYCLES)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `P = product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\t:C->C. (ad:((num->K)->num->K)group#
                       (K->((num->K)->num->K)->(num->K)->num->K)))` THEN
  ABBREV_TAC
   `Lz = padic_tame_kummer_cocycles (p,(c:C ring),h,g) z0 (p EXP 2 + 1)
          (ad:((num->K)->num->K)group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)` THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module k (P:((C->C)->(num->K)->num->K)group#
                (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group
     (FST(P:((C->C)->(num->K)->num->K)group#
            (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `FST(P:((C->C)->(num->K)->num->K)group#
             (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K))`;
      `SND(P:((C->C)->(num->K)->num->K)group#
             (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K))`]
     MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ABBREV_TAC
   `zc = \pr:K#K.
          group_mul
           (FST(P:((C->C)->(num->K)->num->K)group#
                  (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K)))
           (SND P (FST pr) (z1:(C->C)->(num->K)->num->K))
           (SND P (SND pr) (z2:(C->C)->(num->K)->num->K))` THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> (zc:K#K->(C->C)->(num->K)->num->K) (x,y) IN Lz`
  (LABEL_TAC "zcl") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "zc" THEN REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(ad:((num->K)->num->K)group#
            (K->((num->K)->num->K)->(num->K)->num->K))`;
    `c:C ring`; `R:(C->bool)ring`;
    `tw:((num->K)->num->K)->(num->K)->num->K`;
    `ti:((num->K)->num->K)->(num->K)->num->K`;
    `K0:((num->K)->num->K)->bool`; `n2:num`; `lam:C->bool`; `q:num`;
    `\(pr:K#K) (chi:((num->K)->num->K)->C).
        padic_tame_kummer_residue (p,(c:C ring),h,g) z0 (p EXP 2 + 1)
          ((zc:K#K->(C->C)->(num->K)->num->K) pr) chi`;
    `(ring_carrier(k:K ring)) CROSS (ring_carrier k)`]
   FROBENIUS_TWISTED_CHARACTER_MAPS_EQUAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; CARD_CROSS] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `2 * q <= q * q /\ 2 <= q ==> q < q * q`) THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL];
      MAP_EVERY X_GEN_TAC
       [`x:K`; `y:K`; `chi:((num->K)->num->K)->C`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `p EXP 2 + 1`; `k:K ring`;
         `ad:((num->K)->num->K)group#
             (K->((num->K)->num->K)->(num->K)->num->K)`;
         `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
         `(zc:K#K->(C->C)->(num->K)->num->K) (x,y)`;
         `chi:((num->K)->num->K)->C`])
        PADIC_TAME_KUMMER_RESIDUE_COEFFICIENT) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:K`; `y:K`; `chi:((num->K)->num->K)->C`;
        `chi':((num->K)->num->K)->C`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `p EXP 2 + 1`; `k:K ring`;
         `ad:((num->K)->num->K)group#
             (K->((num->K)->num->K)->(num->K)->num->K)`;
         `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
         `(zc:K#K->(C->C)->(num->K)->num->K) (x,y)`;
         `chi:((num->K)->num->K)->C`; `chi':((num->K)->num->K)->C`])
        PADIC_TAME_KUMMER_RESIDUE_MUL) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:K`; `y:K`; `chi:((num->K)->num->K)->C`;
        `chi':((num->K)->num->K)->C`] THEN
      STRIP_TAC THEN
      MATCH_MP_TAC PADIC_TAME_KUMMER_RESIDUE_EQ THEN
      EXISTS_TAC
       `ad:((num->K)->num->K)group#
           (K->((num->K)->num->K)->(num->K)->num->K)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
        `z0:C`; `p EXP 2 + 1`;
        `ad:((num->K)->num->K)group#
            (K->((num->K)->num->K)->(num->K)->num->K)`;
        `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
        `(zc:K#K->(C->C)->(num->K)->num->K) (x,y)`]
       PADIC_TAME_KUMMER_COCYCLES_FACTS) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`x:K`; `y:K`; `chi:((num->K)->num->K)->C`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `p EXP 2 + 1`; `k:K ring`;
         `ad:((num->K)->num->K)group#
             (K->((num->K)->num->K)->(num->K)->num->K)`;
         `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
         `(zc:K#K->(C->C)->(num->K)->num->K) (x,y)`;
         `chi:((num->K)->num->K)->C`; `sg:C->C`; `a:C`;
         `tw:((num->K)->num->K)->(num->K)->num->K`])
        PADIC_TAME_KUMMER_RESIDUE_TWIST) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN EXPAND_TAC "tw" THEN REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC
       [`x:K`; `y:K`; `chi:((num->K)->num->K)->C`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL (ptc_ctx @
        [`p EXP 2 - 1`; `z0:C`; `p EXP 2 + 1`; `k:K ring`;
         `ad:((num->K)->num->K)group#
             (K->((num->K)->num->K)->(num->K)->num->K)`;
         `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
         `(zc:K#K->(C->C)->(num->K)->num->K) (x,y)`;
         `chi:((num->K)->num->K)->C`; `fr:C->C`;
         `ti:((num->K)->num->K)->(num->K)->num->K`])
        PADIC_TAME_KUMMER_RESIDUE_FROBENIUS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN EXPAND_TAC "ti" THEN REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:K` (X_CHOOSE_THEN `y1:K`
   (X_CHOOSE_THEN `x2:K` (X_CHOOSE_THEN `y2:K` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`ring_sub k (x1:K) x2`; `ring_sub k (y1:K) y2`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `p EXP 2 + 1`; `k:K ring`;
     `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`;
     `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`;
     `(zc:K#K->(C->C)->(num->K)->num->K) (x1,y1)`;
     `(zc:K#K->(C->C)->(num->K)->num->K) (x2,y2)`])
    PADIC_TAME_KUMMER_RESIDUE_EQ_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "padic_tame_kummer_residue")) (concl th))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "l1" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EXPAND_TAC "zc" THEN REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN
   `(z1:(C->C)->(num->K)->num->K) IN
    group_carrier
     (FST(P:((C->C)->(num->K)->num->K)group#
            (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K))) /\
    (z2:(C->C)->(num->K)->num->K) IN group_carrier(FST P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL
     [`k:K ring`;
      `FST(P:((C->C)->(num->K)->num->K)group#
             (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K))`;
      `SND(P:((C->C)->(num->K)->num->K)group#
             (K->((C->C)->(num->K)->num->K)->(C->C)->(num->K)->num->K))`]
     th) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC)
   [MODULE_SMUL; MODULE_SUB_SMUL] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_DIV]);;

let PADIC_UNIPOTENT_KUMMER_COCYCLES_CRITICAL = prove
 (`!p (c:C ring) h g (k:K ring) act z0 z1 z2.
 prime p /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\ ~(p = 2) /\
 z0 IN ring_carrier c /\ ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
 field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
 discrete_group_module k (galois_group(padic_number_field p,c) h)
   (krull_topology(padic_number_field p,c) h) (free_module k {i:num | i < 2})
   act /\
 (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
      ==> module_det k (free_module k {i:num | i < 2}) (act t) =
          ring_of_int k (cyclotomic_character c p t)) /\
 (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
  (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (t y) y) < &1) /\ t z0 = z0 /\
        x IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> act t x = x) /\
 (!sg a n. sg IN group_carrier(galois_group(padic_number_field p,c) h) /\
           (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (sg y) y) < &1) /\
           a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
           g(ring_sub c (ring_of_num c n) (ring_add c a (ring_pow c a p))) < &1
           ==> module_trace k (free_module k {i:num | i < 2}) (act sg) =
             ring_of_num k n) /\
 (!sg a n. sg IN group_carrier(galois_group(padic_number_field p,c) h) /\
           (!y. y IN ring_carrier c /\ g y <= &1
       ==> g(ring_sub c (sg y) y) < &1) /\
           a IN ring_carrier c /\ sg z0 = ring_mul c a z0 /\
           g(ring_sub c (ring_of_num c n) (ring_pow c a (p + 1))) < &1
           ==> module_det k (free_module k {i:num | i < 2}) (act sg) =
             ring_of_num k n) /\
 z1 IN (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + 1) (hom_module k
   (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
   (hom_module_action (galois_group(padic_number_field p,c) h) (free_module k
   {i:num | i < 2}) act act)) /\
 z2 IN (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + 1) (hom_module k
   (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
   (hom_module_action (galois_group(padic_number_field p,c) h) (free_module k
   {i:num | i < 2}) act act))
 ==> ?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
             ~(c1 = ring_0 k /\ c2 = ring_0 k) /\
             group_mul (FST (product_module
               (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
               hom_module k (free_module k {i:num | i < 2},free_module k
               {i:num | i < 2}))))
               (SND (product_module
                 (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
                 hom_module k (free_module k {i:num | i < 2},free_module k
                 {i:num | i < 2}))) c1 z1) (SND (product_module
                 (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
                 hom_module k (free_module k {i:num | i < 2},free_module k
                 {i:num | i < 2}))) c2 z2) IN
             (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 + 2)
               (hom_module k (free_module k {i:num | i < 2},free_module k
               {i:num | i < 2})) (hom_module_action
               (galois_group(padic_number_field p,c) h) (free_module k {i:num
               | i < 2}) act act))`,
  REPEAT GEN_TAC THEN PADIC_TAME_FOLD_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PADIC_UNIPOTENT_KUMMER_COCYCLES_CRITICAL_GEN THEN
  ASM_REWRITE_TAC[padic_tame_context] THEN
  ASM_SIMP_TAC[PRIME_TAME_LEVEL_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The dimension of the cocycles of level p^2 - 2. The chain: Lz(p^2 - 2) =  *)
(* Lz(p^2 + 1); any two cocycles of level p^2 + 1 have a nontrivial          *)
(* combination in Lz(p^2 + 2) = Lz(p^2 + p), which lies in the module Z0 of  *)
(* the cocycles that vanish on the tame group; Z0 has every level and        *)
(* dimension at most dim(ad V).                                              *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_LEVEL_ARITH = prove
 (`!p. prime p /\ ~(p = 2)
       ==> (p EXP 2 - 2) + 1 = p EXP 2 - 1 /\
           (p EXP 2 - 1) + 1 = p EXP 2 /\
           ~(p divides (p EXP 2 - 2)) /\ ~(p divides (p EXP 2 - 1)) /\
           (!j. 2 <= j /\ j < p ==> ~(p divides (p EXP 2 + j)))`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `4 <= p EXP 2 /\ p divides (p EXP 2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `2 * 2 <= m ==> 4 <= m`) THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_TAME_LEVEL_ARITH] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p EXP 2 - 2`; `2`] DIVIDES_ADD_REVR) THEN
    ASM_SIMP_TAC[ARITH_RULE `4 <= m ==> (m - 2) + 2 = m`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `p EXP 2`; `j:num`] DIVIDES_ADD_REVR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

let PADIC_UNIPOTENT_KUMMER_COCYCLES_DIMENSION = prove
 (`!p (c:C ring) h g (k:K ring) act z0.
 prime p /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\ ~(p = 2) /\
 z0 IN ring_carrier c /\ ring_pow c z0 (p EXP 2 - 1) = ring_of_num c p /\
 field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
 discrete_group_module k (galois_group(padic_number_field p,c) h)
   (krull_topology(padic_number_field p,c) h) (free_module k {i:num | i < 2})
   act /\
 (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
      ==> module_det k (free_module k {i:num | i < 2}) (act t) =
          ring_of_int k (cyclotomic_character c p t)) /\
 (?(s:(num->num->int->bool)ring) hs d e i f.
    hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
    hopf_cocommutative (padic_integer_ring p,s) hs d /\
    finite_algebra (padic_integer_ring p,s) hs /\
    flat_algebra (padic_integer_ring p,s) hs /\
    local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
    group_isomorphism
     (hopf_point_group (padic_integer_ring p,s,c)
        (hs,h o padic_integer_inclusion p) (d,e,i),
      FST(free_module k {i:num | i < 2})) f /\
    !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
          q IN hopf_points (padic_integer_ring p,s,c)
                (hs,h o padic_integer_inclusion p)
          ==> f(hopf_point_action s t q) = act t (f q))
 ==> finitely_generated_module k
       (subgroup_generated (FST (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
         hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})))) (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
         (hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})) (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {i:num | i < 2}) act act)),SND (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
         hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})))) /\
     module_dimension k
       (subgroup_generated (FST (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
         hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})))) (padic_tame_kummer_cocycles (p,c,h,g) z0 (p EXP 2 - 2)
         (hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})) (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {i:num | i < 2}) act act)),SND (product_module
         (group_carrier(galois_group(padic_number_field p,c) h)) (\t.
         hom_module k (free_module k {i:num | i < 2},free_module k {i:num | i
         < 2})))) <=
     module_dimension k (hom_module k (free_module k {i:num | i <
       2},free_module k {i:num | i < 2})) + 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`k:K ring`; `act:(C->C)->(num->K)->num->K`; `z0:C`])
    PADIC_UNIPOTENT_FLAT_INERTIA_TYPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tame")
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") (LABEL_TAC "dt"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  MP_TAC(SPEC `p:num` PADIC_UNIPOTENT_LEVEL_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `padic_tame_context (p,(c:C ring),h,g) (p EXP 2 - 1) z0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[padic_tame_context]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PADIC_TAME_CONTEXT_FACTS) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `k:K ring`; `act:(C->C)->(num->K)->num->K`])
    PADIC_PLANE_ADJOINT_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_PADIC_TAME_GROUP; GSYM CONJ_ASSOC]; ALL_TAC] THEN
  ABBREV_TAC
   `ad = hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i:num | i < 2})` THEN
  ABBREV_TAC
   `Ad = hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
           (free_module (k:K ring) {i:num | i < 2}) act act` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module] o
    check (fun th ->
      free_in `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`
              (concl th))) THEN
  ABBREV_TAC
   `Lz = \l. padic_tame_kummer_cocycles
              (p,(c:C ring),
               (h:((num->int->bool)#(num->int->bool)->bool)->C),(g:C->real))
              z0 l
              (ad:((num->K)->num->K)group#
                  (K->((num->K)->num->K)->(num->K)->num->K))
              (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K)` THEN
  SUBGOAL_THEN
   `!l. padic_tame_kummer_cocycles
          (p,(c:C ring),
           (h:((num->int->bool)#(num->int->bool)->bool)->C),(g:C->real))
          z0 l
          (ad:((num->K)->num->K)group#
              (K->((num->K)->num->K)->(num->K)->num->K))
          (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) =
        (Lz:num->((C->C)->(num->K)->num->K)->bool) l`
  (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "lz" th) THENL
   [EXPAND_TAC "Lz" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Z0 = {z | z IN continuous_crossed_homomorphisms
                    (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,c) h)
                    (ad:((num->K)->num->K)group#
                        (K->((num->K)->num->K)->(num->K)->num->K))
                    (Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K) /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> z t = group_id(FST ad)}` THEN
  SUBGOAL_THEN
   `!l. p EXP 2 - 2 <= l /\ l < p EXP 2 + p /\ ~(p divides l) /\
        ~(l = p EXP 2 + 1)
        ==> (Lz:num->((C->C)->(num->K)->num->K)->bool) l SUBSET Lz(l + 1)`
  (LABEL_TAC "step") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL (ptc_ctx @
      [`k:K ring`; `act:(C->C)->(num->K)->num->K`; `z0:C`; `l:num`])
      PADIC_UNIPOTENT_KUMMER_COCYCLES_STEP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 - 2) SUBSET
    Lz(p EXP 2 + 1)`
  (LABEL_TAC "low") THENL
   [TRANS_TAC SUBSET_TRANS
     `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 - 1)` THEN
    CONJ_TAC THENL
     [USE_THEN "step" (MP_TAC o SPEC `p EXP 2 - 2`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC SUBSET_TRANS
     `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2)` THEN
    CONJ_TAC THENL
     [USE_THEN "step" (MP_TAC o SPEC `p EXP 2 - 1`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "lz" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC PADIC_TAME_KUMMER_COCYCLES_MONO THEN
    MATCH_MP_TAC PADIC_TAME_KUMMER_LEVEL_STEP_P THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 2 <= j /\ j <= p
        ==> (Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 + 2) SUBSET
            Lz(p EXP 2 + j)`
  (LABEL_TAC "high") THENL
   [INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
    ASM_CASES_TAC `j = 1` THENL
     [ASM_REWRITE_TAC[ARITH; SUBSET_REFL]; ALL_TAC] THEN
    TRANS_TAC SUBSET_TRANS
     `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 + j)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `m + SUC j = (m + j) + 1`] THEN
    USE_THEN "step" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `k:K ring`;
     `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`;
     `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`])
    PADIC_TAME_TRIVIAL_COCYCLES_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`]
     CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Z0:((C->C)->(num->K)->num->K)->bool) SUBSET Lz(p EXP 2 - 2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Z0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
    USE_THEN "lz" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC PADIC_TAME_KUMMER_COCYCLES_TRIVIAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 + 2) SUBSET Z0`
  (LABEL_TAC "top") THENL
   [TRANS_TAC SUBSET_TRANS
     `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 + p)` THEN
    CONJ_TAC THENL
     [USE_THEN "high" MATCH_MP_TAC THEN ASM_SIMP_TAC[LE_REFL; PRIME_GE_2];
      MP_TAC(ISPECL (ptc_ctx @
        [`k:K ring`; `act:(C->C)->(num->K)->num->K`; `z0:C`])
        PADIC_TAME_KUMMER_COCYCLES_TOP) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `p EXP 2 - 2`; `k:K ring`;
     `ad:((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)`;
     `Ad:(C->C)->((num->K)->num->K)->(num->K)->num->K`])
    (PTF SUBMODULE_PADIC_TAME_KUMMER_COCYCLES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `product_module
      (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
      (\t:C->C. (ad:((num->K)->num->K)group#
                    (K->((num->K)->num->K)->(num->K)->num->K)))`;
    `Z0:((C->C)->(num->K)->num->K)->bool`;
    `(Lz:num->((C->C)->(num->K)->num->K)->bool) (p EXP 2 - 2)`]
    MODULE_DIMENSION_LE_SUC_OF_DEPENDENT_PAIRS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(C->C)->(num->K)->num->K`; `y:(C->C)->(num->K)->num->K`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (ptc_ctx @
      [`k:K ring`; `act:(C->C)->(num->K)->num->K`; `z0:C`;
       `x:(C->C)->(num->K)->num->K`; `y:(C->C)->(num->K)->num->K`])
      PADIC_UNIPOTENT_KUMMER_COCYCLES_CRITICAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "low" (fun th -> ASM_SMT_TAC[th; SUBSET]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:K` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:K` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "top" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The unipotent case of the flat tangent bound, with the determinant among  *)
(* its hypotheses: the classes of the cocycles of level p^2 - 2 are a finite *)
(* submodule of the first cohomology of dimension at most h^0 + 1 that holds *)
(* the classes with a flat tangent lift.                                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND_DET =
  let lemma = prove
   (`!a b c d. &a - &b:int = &c - &d ==> c <= d + 1 ==> a <= b + 1`,
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC) in
  prove
 (`!p (c:C ring) h g (k:K ring) act.
 prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
 algebraic_extension(padic_number_field p,c) h /\
 nonarchimedean_absolute_value c g /\
 (!x. x IN ring_carrier c
      ==> (g x <= &1 <=>
           integral_element (padic_integer_ring p,c)
            (h o padic_integer_inclusion p) x)) /\
 field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
 discrete_group_module k (galois_group(padic_number_field p,c) h)
   (krull_topology(padic_number_field p,c) h) (free_module k {i:num | i < 2})
   act /\
 (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
      ==> module_det k (free_module k {i:num | i < 2}) (act t) =
          ring_of_int k (cyclotomic_character c p t)) /\
 (?(s:(num->num->int->bool)ring) hs d e i f.
    hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
    hopf_cocommutative (padic_integer_ring p,s) hs d /\
    finite_algebra (padic_integer_ring p,s) hs /\
    flat_algebra (padic_integer_ring p,s) hs /\
    local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
    group_isomorphism
     (hopf_point_group (padic_integer_ring p,s,c)
        (hs,h o padic_integer_inclusion p) (d,e,i),
      FST(free_module k {i:num | i < 2})) f /\
    !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
          q IN hopf_points (padic_integer_ring p,s,c)
                (hs,h o padic_integer_inclusion p)
          ==> f(hopf_point_action s t q) = act t (f q))
 ==> ?Lt. submodule k (group_continuous_cohomology
   (galois_group(padic_number_field p,c) h) (krull_topology(padic_number_field
   p,c) h) (hom_module k (free_module k {i:num | i < 2},free_module k {i:num |
   i < 2})) (hom_module_action (galois_group(padic_number_field p,c) h)
   (free_module k {i:num | i < 2}) act act) 1) Lt /\ FINITE Lt /\
          module_dimension k
           (subgroup_generated (FST (group_continuous_cohomology
             (galois_group(padic_number_field p,c) h)
             (krull_topology(padic_number_field p,c) h) (hom_module k
             (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
             (hom_module_action (galois_group(padic_number_field p,c) h)
             (free_module k {i:num | i < 2}) act act) 1)) Lt,SND
             (group_continuous_cohomology (galois_group(padic_number_field
             p,c) h) (krull_topology(padic_number_field p,c) h) (hom_module k
             (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
             (hom_module_action (galois_group(padic_number_field p,c) h)
             (free_module k {i:num | i < 2}) act act) 1)) <=
          module_dimension k (group_continuous_cohomology
            (galois_group(padic_number_field p,c) h)
            (krull_topology(padic_number_field p,c) h) (hom_module k
            (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
            (hom_module_action (galois_group(padic_number_field p,c) h)
            (free_module k {i:num | i < 2}) act act) 0) + 1 /\
          {right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
        p,c) h) (hom_module k (free_module k {i:num | i < 2},free_module k
        {i:num | i < 2})) 1))
         (group_continuous_cocycles (galois_group(padic_number_field p,c) h)
           (krull_topology(padic_number_field p,c) h) (hom_module k
           (free_module k {i:num | i < 2},free_module k {i:num | i < 2}))
           (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {i:num | i < 2}) act act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c) h)
        (krull_topology(padic_number_field p,c) h) (hom_module k (free_module
        k {i:num | i < 2},free_module k {i:num | i < 2})) (hom_module_action
        (galois_group(padic_number_field p,c) h) (free_module k {i:num | i <
        2}) act act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c) h) 1)
        (\t. z(t 0))) | z | z IN (continuous_crossed_homomorphisms
        (galois_group(padic_number_field p,c) h)
        (krull_topology(padic_number_field p,c) h) (hom_module k (free_module
        k {i:num | i < 2},free_module k {i:num | i < 2})) (hom_module_action
        (galois_group(padic_number_field p,c) h) (free_module k {i:num | i <
        2}) act act)) /\
      flat_galois_module (padic_integer_ring p,c)
        (h o padic_integer_inclusion p)
        (FST(free_module (dual_numbers_ring k) {i:num | i < 2}))
        (tangent_lift 2 k act z)} SUBSET Lt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PRIME_TAME_LEVEL_ARITH) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`; `p EXP 2 - 1`]
    PADIC_TAME_UNIFORMIZER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`k:K ring`; `act:(C->C)->(num->K)->num->K`; `z0:C`])
    PADIC_UNIPOTENT_FLAT_INERTIA_TYPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tame" o CONJUNCT1) THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`k:K ring`; `act:(C->C)->(num->K)->num->K`; `z0:C`])
    PADIC_UNIPOTENT_KUMMER_COCYCLES_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `padic_tame_context (p,(c:C ring),h,g) (p EXP 2 - 1) z0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[padic_tame_context]; ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`p EXP 2 - 1`; `z0:C`; `k:K ring`; `act:(C->C)->(num->K)->num->K`])
    PADIC_PLANE_ADJOINT_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_PADIC_TAME_GROUP; GSYM CONJ_ASSOC]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 2]) THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ptc_ctx @
    [`k:K ring`; `2`; `act:(C->C)->(num->K)->num->K`; `z0:C`])
    PADIC_FLAT_TAME_KUMMER_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let lz = rand(concl(el 0 ths)) in
    let pm = rand(rator(concl(el 0 ths))) in
    MAP_EVERY ASSUME_TAC ths THEN
    EXISTS_TAC (rand(concl(el 4 ths))) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     (mk_comb(`FINITE:(((C->C)->(num->K)->num->K)->bool)->bool`,lz))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`;
        mk_pair(list_mk_icomb "subgroup_generated"
                  [mk_icomb(`FST:A#B->A`,pm); lz],
                mk_icomb(`SND:A#B->B`,pm))]
       CARD_MODULE_DIMENSION) THEN
      ASM_REWRITE_TAC[FST] THEN
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [SUBMODULE_GEN] (el 0 ths))) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR] THEN
      MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
      `krull_topology(padic_number_field p,(c:C ring)) h`;
      rand(rator lz); rand lz; lz]
     MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP lemma o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

the_interface := flat_unipotent_count_saved_interface;;
type_invention_error := flat_unipotent_count_saved_tie;;
