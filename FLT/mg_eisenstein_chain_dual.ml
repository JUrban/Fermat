(* ========================================================================= *)
(* THE PARTNER OF THE EISENSTEIN PART OF THE TORSION OF J_0(p) UNDER THE     *)
(* WEIL PAIRING HAS A CHAIN WITH STEPS OF PRIME ORDER THAT CARRY THE TRIVIAL *)
(* ACTION OR THE CYCLOTOMIC CHARACTER.                                       *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, J = jzero k h p with the  *)
(* action hecke_module_bar k h p of the Hecke operators and the action       *)
(* mg_jzero_act k of the automorphisms of k, n a nonzero number, X the       *)
(* classes of J killed by n, and for a prime s let t_s be the operator       *)
(* T_s - eisenstein_system p s. For a set S0 of primes the file defines      *)
(*   jzero_eisenstein_dual_filtration k h p S0 n d:                          *)
(*     the classes u of X with e u (pi x) = 1 for every product pi of d      *)
(*     operators t_s, s a prime outside S0, every x in X and every           *)
(*     divisorial Weil pairing e of the level n: the orthogonal, in X, of    *)
(*     the image of X under the products of d operators.                     *)
(* The partner jzero_eisenstein_dual_part k h p S0 n of the Eisenstein part  *)
(* is the union of these sets over d                                         *)
(* (JZERO_EISENSTEIN_DUAL_PART_FILTRATION). The file proves:                 *)
(*  - general lemmas on a pairing e of a subgroup s of a group G with        *)
(*    values other than 0 in an integral domain, multiplicative in each      *)
(*    argument: the rules for the neutral element, powers, inverses and      *)
(*    quotients on both sides (PAIRING_LEFT_ID, .., PAIRING_RIGHT_DIV), the  *)
(*    elements orthogonal to a given one are closed under the group          *)
(*    operations (PAIRING_LEFT_ORTHOGONAL), and THE QUADRATIC ADJOINT: if    *)
(*    ph maps s into itself and e (ph x) (ph y) = e x y ^ c, then with       *)
(*      Q x = ph (ph x) * x^c / (ph x)^(1 + c)       ((ph - 1)(ph - c) x)    *)
(*    one has e (Q u) (ph (ph w)) = e u (Q w) ^ c                            *)
(*    (PAIRING_QUADRATIC_ADJOINT); so Q u is orthogonal to ph (ph w) when u  *)
(*    is orthogonal to Q w (PAIRING_QUADRATIC_ORTHOGONAL).                   *)
(*  - JZERO_TORSION_GALOIS, JZERO_WEIL_PAIRING_FACTS: X is a subgroup of J   *)
(*    mapped to itself by the automorphisms of k; a divisorial Weil pairing  *)
(*    of the level n on X is such a pairing, with n-th roots of unity as     *)
(*    values, nondegenerate on the left, and an automorphism a of k maps X   *)
(*    onto X with e (a x) (a y) = a (e x y).                                 *)
(*  - JZERO_EISENSTEIN_ITLIST_CLAUSES: a product of operators t_s maps X     *)
(*    into X and commutes with the automorphisms of k (it is the action of   *)
(*    one element of the Hecke algebra; the operators are not required to    *)
(*    commute with one another anywhere in the file).                        *)
(*  - The sets of the filtration are subgroups of J (.._SUBGROUP), they      *)
(*    increase with d (.._MONO: a product of d + 1 operators is a product of *)
(*    d operators after one operator, which maps X into X), they are mapped  *)
(*    to themselves by the automorphisms of k (.._GALOIS: the automorphisms  *)
(*    commute with the operators), and the first is trivial (.._ZERO: a      *)
(*    pairing exists and is nondegenerate).                                  *)
(*  - JZERO_EISENSTEIN_DUAL_FILTRATION_QUADRATIC: let f be an automorphism   *)
(*    of k that raises the n-th roots of unity to the power r, r a prime     *)
(*    outside S0 that does not divide p, with f (f x) * x^r = T_r (f x) on   *)
(*    X. Then Q x = t_r (f x) on X, and Q maps the set of index d + 1 into   *)
(*    the set of index d: for u in the former and y = pi x one writes        *)
(*    y = f (f w) with w = pi x2, f (f x2) = x; then Q w = t_r (pi (f x2))   *)
(*    is a product of d + 1 operators at a class of X, so u is orthogonal to *)
(*    it, and the quadratic adjoint gives e (Q u) y = 1.                     *)
(*  - JZERO_EISENSTEIN_DUAL_PART_CHAIN: for primes p, q with q other than p  *)
(*    the partner of the Eisenstein part of J[q^m] away from {p,q} is the    *)
(*    end of a chain of subgroups from 1, each mapped to itself by the       *)
(*    automorphisms of k, with steps of order q that carry the trivial       *)
(*    action or the action through the cyclotomic character modulo q         *)
(*    (GROUP_ACTION_CHARACTER_CHAIN of FLT/mg_eisenstein_chain_group.ml      *)
(*    for the filtration above; the partner is finite, so it is one of the   *)
(*    sets of the filtration). The statement also has "q divides p - 1",     *)
(*    which the proof does not use. It rests on two theorems on the          *)
(*    automorphisms of k: the cyclotomic character is multiplicative         *)
(*    (QBAR_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE of FLT/                      *)
(*    mg_eisenstein_chain_setting.ml), and every automorphism has a          *)
(*    conjugate of a Frobenius element at a prime r outside {p,q} that       *)
(*    generates the same cyclic group on J[q^m] and satisfies the quadratic  *)
(*    equation there (JZERO_FROBENIUS_GENERATOR of FLT/                      *)
(*    mg_eisenstein_chain_main.ml).                                          *)
(* Numeral priority: num, then int, then real, pinned after the needs lines; *)
(* the interface and type_invention_error are restored at the end.           *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 24 theorems of this file are kept.  *)

let mg_eisenstein_chain_dual_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_main.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_base.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
type_invention_error := false;;
needs "FLT/mg_weil_orth.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_group.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_setting.ml";;

let mg_eisenstein_chain_dual_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* THE DEFINITION. The classes u killed by n that are orthogonal, for every  *)
(* divisorial Weil pairing e of the level n, to the image of the classes     *)
(* killed by n under every product of d operators t_s = T_s -                *)
(* eisenstein_system p s, s a prime outside S0. The partner of the           *)
(* Eisenstein part of J[n] (jzero_eisenstein_dual_part) is their union.      *)
(* ------------------------------------------------------------------------- *)

let jzero_eisenstein_dual_filtration = new_definition
 `jzero_eisenstein_dual_filtration (k:A ring) (h:real->A) p S0 n d =
    {u | u IN group_carrier (jzero k h p) /\
         group_pow (jzero k h p) u n = group_id (jzero k h p) /\
         !l x e.
           ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = d /\
           x IN group_carrier (jzero k h p) /\
           group_pow (jzero k h p) x n = group_id (jzero k h p) /\
           curve_divisorial_weil_pairing
             (k,modular_function_field_bar k h p) (laurent_const k) n e
           ==> e u (ITLIST (\s y. hecke_module_bar k h p
                                   (ring_sub hecke_alg (hecke_gen s)
                                     (ring_of_int hecke_alg
                                       (eisenstein_system p s))) y)
                           l x) =
               ring_1 k}`;;

let IN_JZERO_EISENSTEIN_DUAL_FILTRATION = prove
 (`!(k:A ring) (h:real->A) p S0 n d u.
     u IN jzero_eisenstein_dual_filtration k h p S0 n d <=>
     u IN group_carrier (jzero k h p) /\
     group_pow (jzero k h p) u n = group_id (jzero k h p) /\
     !l x e.
       ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = d /\
       x IN group_carrier (jzero k h p) /\
       group_pow (jzero k h p) x n = group_id (jzero k h p) /\
       curve_divisorial_weil_pairing
         (k,modular_function_field_bar k h p) (laurent_const k) n e
       ==> e u (ITLIST (\s y. hecke_module_bar k h p
                               (ring_sub hecke_alg (hecke_gen s)
                                 (ring_of_int hecke_alg
                                   (eisenstein_system p s))) y)
                       l x) =
           ring_1 k`,
  REWRITE_TAC[jzero_eisenstein_dual_filtration; IN_ELIM_THM]);;

let JZERO_EISENSTEIN_DUAL_PART_FILTRATION = prove
 (`!(k:A ring) (h:real->A) p S0 n u.
     u IN jzero_eisenstein_dual_part k h p S0 n <=>
     ?d. u IN jzero_eisenstein_dual_filtration k h p S0 n d`,
  REWRITE_TAC[IN_JZERO_EISENSTEIN_DUAL_PART;
              IN_JZERO_EISENSTEIN_DUAL_FILTRATION;
              RIGHT_EXISTS_AND_THM]);;

(* ========================================================================= *)
(* A pairing e of a subgroup s of a group G with values other than 0 in an   *)
(* integral domain r, multiplicative in each argument.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The neutral element, powers, quotients and inverses in the left argument. *)
(* ------------------------------------------------------------------------- *)

let PAIRING_LEFT_ID = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s y.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        y IN s
        ==> e (group_id G) y = ring_1 r`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom sub val mul ys" THEN
  SUBGOAL_THEN `(group_id G:A) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->A->K) (group_id G) y IN ring_carrier r /\
    ~(e (group_id G) y = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:K ring`; `(e:A->A->K) (group_id G) y`] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
  REMOVE_THEN "mul"
   (MP_TAC o SPECL [`group_id G:A`; `group_id G:A`; `y:A`]) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN MESON_TAC[]);;

let PAIRING_LEFT_POW = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s x y m.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        x IN s /\ y IN s
        ==> e (group_pow G x m) y = ring_pow r (e x y) m`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom sub val mul xs ys" THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[group_pow; ring_pow] THENL
   [MATCH_MP_TAC PAIRING_LEFT_ID THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_POW]]);;

let PAIRING_LEFT_DIV = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s x x' y.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        x IN s /\ x' IN s /\ y IN s
        ==> ring_mul r (e (group_div G x x') y) (e x' y) = e x y`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom sub val mul x1 x2 ys" THEN
  USE_THEN "sub" (LABEL_TAC "car" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REMOVE_THEN "mul"
   (MP_TAC o SPECL [`group_div G (x:A) x'`; `x':A`; `y:A`]) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_DIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

let PAIRING_LEFT_INV = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s x y.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        x IN s /\ y IN s
        ==> ring_mul r (e (group_inv G x) y) (e x y) = ring_1 r`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom sub val mul xs ys" THEN
  USE_THEN "sub" (LABEL_TAC "car" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`G:A group`; `r:K ring`; `e:A->A->K`; `s:A->bool`; `y:A`]
    PAIRING_LEFT_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL [`group_inv G (x:A)`; `x:A`; `y:A`]) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_INV; GROUP_MUL_LINV] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same in the right argument: the rules above for \x y. e y x.          *)
(* ------------------------------------------------------------------------- *)

let PAIRING_RIGHT_POW = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s x y m.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x y y'. x IN s /\ y IN s /\ y' IN s
                  ==> e x (group_mul G y y') = ring_mul r (e x y) (e x y')) /\
        x IN s /\ y IN s
        ==> e x (group_pow G y m) = ring_pow r (e x y) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `r:K ring`; `\(x:A) (y:A). (e:A->A->K) y x`;
                 `s:A->bool`; `y:A`; `x:A`; `m:num`] PAIRING_LEFT_POW) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let PAIRING_RIGHT_DIV = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s x y y'.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x y y'. x IN s /\ y IN s /\ y' IN s
                  ==> e x (group_mul G y y') = ring_mul r (e x y) (e x y')) /\
        x IN s /\ y IN s /\ y' IN s
        ==> ring_mul r (e x (group_div G y y')) (e x y') = e x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `r:K ring`; `\(x:A) (y:A). (e:A->A->K) y x`;
                 `s:A->bool`; `y:A`; `y':A`; `x:A`] PAIRING_LEFT_DIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of s orthogonal to a given element y of s are closed under   *)
(* the group operations.                                                     *)
(* ------------------------------------------------------------------------- *)

let PAIRING_LEFT_ORTHOGONAL = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s y.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        y IN s
        ==> e (group_id G) y = ring_1 r /\
            (!u. u IN s /\ e u y = ring_1 r
                 ==> e (group_inv G u) y = ring_1 r) /\
            (!u v. u IN s /\ v IN s /\
                   e u y = ring_1 r /\ e v y = ring_1 r
                   ==> e (group_mul G u v) y = ring_1 r)`,
  REPEAT GEN_TAC THEN INTRO_TAC "dom sub val mul ys" THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PAIRING_LEFT_ID THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_inv G (u:A) IN s` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->A->K) (group_inv G u) y IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `r:K ring`; `e:A->A->K`; `s:A->bool`;
                   `u:A`; `y:A`] PAIRING_LEFT_INV) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:A->A->K) (group_mul G u v) y = ring_mul r (e u y) (e v y)`
    SUBST1_TAC THENL
     [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_MUL_LID; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* THE QUADRATIC ADJOINT. Let ph map s into itself and scale the pairing by  *)
(* the exponent c: e (ph x) (ph y) = e x y ^ c. Write                        *)
(*   Q x = ph (ph x) * x^c / (ph x)^(1 + c)                                  *)
(* (in additive words: (ph - 1)(ph - c) x). Then                             *)
(*   e (Q u) (ph (ph w)) = e u (Q w) ^ c.                                    *)
(* Both sides, multiplied by e u (ph w) ^ (c * (1 + c)), are equal to        *)
(* e u w ^ (c * c) * e u (ph (ph w)) ^ c, and the values are not 0 in an     *)
(* integral domain.                                                          *)
(* ------------------------------------------------------------------------- *)

let PAIRING_QUADRATIC_ADJOINT =
  let lemma = prove
   (`!(r:K ring) a b c0 v w c.
        integral_domain r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r) /\ c0 IN ring_carrier r /\ v IN ring_carrier r /\
        w IN ring_carrier r /\
        ring_mul r v (ring_pow r (ring_pow r b c) (1 + c)) =
        ring_mul r (ring_pow r (ring_pow r a c) c) (ring_pow r c0 c) /\
        ring_mul r w (ring_pow r b (1 + c)) =
        ring_mul r c0 (ring_pow r a c)
        ==> v = ring_pow r w c`,
    REPEAT GEN_TAC THEN INTRO_TAC "dom a b bnz c0 v w e1 e2" THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`r:K ring`; `ring_pow r (ring_pow r (b:K) c) (1 + c)`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_POW];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    REMOVE_THEN "e1" SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_pow r (ring_mul r c0 (ring_pow r (a:K) c)) c` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      REMOVE_THEN "e2" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]) in
  prove
   (`!(G:A group) (r:K ring) (e:A->A->K) s (ph:A->A) c u w.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN s /\ y IN s /\ y' IN s
                  ==> e x (group_mul G y y') = ring_mul r (e x y) (e x y')) /\
        (!x. x IN s ==> ph x IN s) /\
        (!x y. x IN s /\ y IN s
               ==> e (ph x) (ph y) = ring_pow r (e x y) c) /\
        u IN s /\ w IN s
        ==> e (group_div G
                (group_mul G (ph (ph u)) (group_pow G u c))
                (group_pow G (ph u) (1 + c)))
              (ph (ph w)) =
            ring_pow r
             (e u (group_div G
                    (group_mul G (ph (ph w)) (group_pow G w c))
                    (group_pow G (ph w) (1 + c))))
             c`,
    REPEAT GEN_TAC THEN INTRO_TAC "dom sub val ml mr phs sim us ws" THEN
    SUBGOAL_THEN
     `(ph:A->A) u IN s /\ ph (ph u) IN s /\ ph w IN s /\ ph (ph w) IN s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow G (u:A) c IN s /\ group_pow G (w:A) c IN s /\
      group_pow G ((ph:A->A) u) (1 + c) IN s /\
      group_pow G (ph w) (1 + c) IN s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((ph:A->A) (ph u)) (group_pow G u c) IN s /\
      group_mul G (ph (ph w)) (group_pow G w c) IN s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div G (group_mul G ((ph:A->A) (ph u)) (group_pow G u c))
                  (group_pow G (ph u) (1 + c)) IN s /\
      group_div G (group_mul G (ph (ph w)) (group_pow G w c))
                  (group_pow G (ph w) (1 + c)) IN s`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->A->K) (ph (ph u)) (ph (ph w)) =
      ring_pow r (ring_pow r (e u w) c) c`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_pow r ((e:A->A->K) ((ph:A->A) u) (ph w)) c` THEN
      CONJ_TAC THENL
       [USE_THEN "sim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        AP_THM_TAC THEN AP_TERM_TAC THEN
        USE_THEN "sim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->A->K) ((ph:A->A) u) (ph (ph w)) = ring_pow r (e u (ph w)) c`
    ASSUME_TAC THENL
     [USE_THEN "sim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->A->K) (group_pow G u c) ((ph:A->A) (ph w)) =
      ring_pow r (e u (ph (ph w))) c /\
      e (group_pow G (ph u) (1 + c)) (ph (ph w)) =
      ring_pow r (e (ph u) (ph (ph w))) (1 + c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC PAIRING_LEFT_POW THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->A->K) u (group_pow G w c) = ring_pow r (e u w) c /\
      e u (group_pow G ((ph:A->A) w) (1 + c)) =
      ring_pow r (e u (ph w)) (1 + c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC PAIRING_RIGHT_POW THEN
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`(e:A->A->K) u w`; `(e:A->A->K) u ((ph:A->A) w)`;
      `(e:A->A->K) u ((ph:A->A) (ph w))`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`G:A group`; `r:K ring`; `e:A->A->K`; `s:A->bool`;
        `group_mul G ((ph:A->A) (ph u)) (group_pow G u c)`;
        `group_pow G ((ph:A->A) u) (1 + c)`; `(ph:A->A) (ph w)`]
       PAIRING_LEFT_DIV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(e:A->A->K) (group_mul G ((ph:A->A) (ph u)) (group_pow G u c))
                    (ph (ph w)) =
        ring_mul r (e (ph (ph u)) (ph (ph w)))
                   (e (group_pow G u c) (ph (ph w)))`
      SUBST1_TAC THENL
       [USE_THEN "ml" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`G:A group`; `r:K ring`; `e:A->A->K`; `s:A->bool`; `u:A`;
        `group_mul G ((ph:A->A) (ph w)) (group_pow G w c)`;
        `group_pow G ((ph:A->A) w) (1 + c)`]
       PAIRING_RIGHT_DIV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(e:A->A->K) u (group_mul G ((ph:A->A) (ph w)) (group_pow G w c)) =
        ring_mul r (e u (ph (ph w))) (e u (group_pow G w c))`
      SUBST1_TAC THENL
       [USE_THEN "mr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]]);;

let PAIRING_QUADRATIC_ORTHOGONAL = prove
 (`!(G:A group) (r:K ring) (e:A->A->K) s (ph:A->A) c u w.
        integral_domain r /\ s subgroup_of G /\
        (!x y. x IN s /\ y IN s
               ==> e x y IN ring_carrier r /\ ~(e x y = ring_0 r)) /\
        (!x x' y. x IN s /\ x' IN s /\ y IN s
                  ==> e (group_mul G x x') y = ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN s /\ y IN s /\ y' IN s
                  ==> e x (group_mul G y y') = ring_mul r (e x y) (e x y')) /\
        (!x. x IN s ==> ph x IN s) /\
        (!x y. x IN s /\ y IN s
               ==> e (ph x) (ph y) = ring_pow r (e x y) c) /\
        u IN s /\ w IN s /\
        e u (group_div G
              (group_mul G (ph (ph w)) (group_pow G w c))
              (group_pow G (ph w) (1 + c))) = ring_1 r
        ==> e (group_div G
                (group_mul G (ph (ph u)) (group_pow G u c))
                (group_pow G (ph u) (1 + c)))
              (ph (ph w)) = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `r:K ring`; `e:A->A->K`; `s:A->bool`;
                 `ph:A->A`; `c:num`; `u:A`; `w:A`]
    PAIRING_QUADRATIC_ADJOINT) THEN
  ASM_REWRITE_TAC[RING_POW_ONE]);;

(* ========================================================================= *)
(* The instance: the classes of J_0(p) killed by n, the automorphisms of k,  *)
(* the operators t_s and a divisorial Weil pairing of the level n.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The classes killed by n form a subgroup that the automorphisms of k map   *)
(* to itself.                                                                *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_GALOIS = prove
 (`!(k:A ring) (h:real->A) p n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> {x | x IN group_carrier (jzero k h p) /\
                 group_pow (jzero k h p) x n = group_id (jzero k h p)}
            subgroup_of jzero k h p /\
            (!a x. a IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
                   x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p)
                   ==> mg_jzero_act k a x IN group_carrier (jzero k h p) /\
                       group_pow (jzero k h p) (mg_jzero_act k a x) n =
                       group_id (jzero k h p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`hecke_alg`; `jzero (k:A ring) (h:real->A) p`;
      `hecke_module_bar (k:A ring) (h:real->A) p`]
     SUBMODULE_IMP_SUBGROUP) THEN
    MATCH_MP_TAC SUBMODULE_GROUP_POW_EQ_ID THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `mg_jzero_act (k:A ring) a x IN group_carrier (jzero k h p) /\
      group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k a)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)])]);;

(* ------------------------------------------------------------------------- *)
(* A divisorial Weil pairing e of the level n on the classes killed by n:    *)
(* its values are n-th roots of unity in the field k, it is multiplicative   *)
(* in each argument and nondegenerate on the left, and an automorphism a of  *)
(* k maps the classes killed by n onto themselves with                       *)
(* e (a x) (a y) = a (e x y). (The theorems on divisorial Weil pairings of   *)
(* FLT/curveweilpair.ml and FLT/mg_weil_orth.ml at the function              *)
(* field of X_0(p) over k: FLT/mg_ip_dual_base.ml.)                          *)
(* ------------------------------------------------------------------------- *)

let JZERO_WEIL_PAIRING_FACTS = prove
 (`!(k:A ring) (h:real->A) p n e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0) /\
        curve_divisorial_weil_pairing
          (k,modular_function_field_bar k h p) (laurent_const k) n e
        ==> integral_domain k /\
            (!x y. x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p) /\
                   y IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) y n = group_id (jzero k h p)
                   ==> e x y IN ring_carrier k /\ ~(e x y = ring_0 k)) /\
            (!x y. x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p) /\
                   y IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) y n = group_id (jzero k h p)
                   ==> ring_pow k (e x y) n = ring_1 k) /\
            (!x x' y.
                   x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p) /\
                   x' IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x' n = group_id (jzero k h p) /\
                   y IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) y n = group_id (jzero k h p)
                   ==> e (group_mul (jzero k h p) x x') y =
                       ring_mul k (e x y) (e x' y)) /\
            (!x y y'.
                   x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p) /\
                   y IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) y n = group_id (jzero k h p) /\
                   y' IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) y' n = group_id (jzero k h p)
                   ==> e x (group_mul (jzero k h p) y y') =
                       ring_mul k (e x y) (e x y')) /\
            (!a. a IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                 ==> (!y. y IN group_carrier (jzero k h p) /\
                          group_pow (jzero k h p) y n =
                          group_id (jzero k h p)
                          ==> ?x. x IN group_carrier (jzero k h p) /\
                                  group_pow (jzero k h p) x n =
                                  group_id (jzero k h p) /\
                                  mg_jzero_act k a x = y) /\
                     (!x y. x IN group_carrier (jzero k h p) /\
                            group_pow (jzero k h p) x n =
                            group_id (jzero k h p) /\
                            y IN group_carrier (jzero k h p) /\
                            group_pow (jzero k h p) y n =
                            group_id (jzero k h p)
                            ==> e (mg_jzero_act k a x) (mg_jzero_act k a y) =
                                a (e x y)) /\
                     a (ring_1 k) = ring_1 k) /\
            (!x. x IN group_carrier (jzero k h p) /\
                 group_pow (jzero k h p) x n = group_id (jzero k h p) /\
                 (!y. y IN group_carrier (jzero k h p) /\
                      group_pow (jzero k h p) y n = group_id (jzero k h p)
                      ==> e x y = ring_1 k)
                 ==> x = group_id (jzero k h p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "fx")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "co")))))) THEN
  USE_THEN "co" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[curve_over]) THEN
  REWRITE_TAC[jzero; mg_jzero_act] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`modular_function_field_bar (k:A ring) (h:real->A) p`;
      `laurent_const (k:A ring)`; `n:num`] THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) (h:real->A) p`;
      `laurent_const (k:A ring)`; `n:num`;
      `e:mg_jzero_class->mg_jzero_class->A`;
      `x:mg_jzero_class`; `y:mg_jzero_class`]
     CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `a:A->A`]
      MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) (h:real->A) p`;
      `laurent_const (k:A ring)`; `n:num`;
      `e:mg_jzero_class->mg_jzero_class->A`;
      `laurent_coeffmap (k:A ring,k) a`; `a:A->A`]
      CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]);
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_LEFT_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `e:mg_jzero_class->mg_jzero_class->A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A product of operators t_s, s prime outside S0, maps classes to classes,  *)
(* keeps the classes killed by n and commutes with the automorphisms of k:   *)
(* it is the action of one element of hecke_alg (MODULE_ITLIST_SMUL).        *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_ITLIST_CLAUSES = prove
 (`!(k:A ring) (h:real->A) p S0 l.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        ALL (\s. prime s /\ ~(s IN S0)) l
        ==> (!x. x IN group_carrier (jzero k h p)
                 ==> ITLIST (\s y. hecke_module_bar k h p
                                    (ring_sub hecke_alg (hecke_gen s)
                                      (ring_of_int hecke_alg
                                        (eisenstein_system p s))) y) l x IN
                     group_carrier (jzero k h p)) /\
            (!x n. x IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) x n = group_id (jzero k h p)
                   ==> group_pow (jzero k h p)
                        (ITLIST (\s y. hecke_module_bar k h p
                                        (ring_sub hecke_alg (hecke_gen s)
                                          (ring_of_int hecke_alg
                                            (eisenstein_system p s))) y)
                                l x) n =
                       group_id (jzero k h p)) /\
            (!a x. a IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
                   x IN group_carrier (jzero k h p)
                   ==> mg_jzero_act k a
                        (ITLIST (\s y. hecke_module_bar k h p
                                        (ring_sub hecke_alg (hecke_gen s)
                                          (ring_of_int hecke_alg
                                            (eisenstein_system p s))) y)
                                l x) =
                       ITLIST (\s y. hecke_module_bar k h p
                                      (ring_sub hecke_alg (hecke_gen s)
                                        (ring_of_int hecke_alg
                                          (eisenstein_system p s))) y)
                              l (mg_jzero_act k a x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(mg_ekb_inst [] MODULE_ITLIST_SMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[JZERO_EISENSTEIN_OPERATOR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `b = ITLIST (\s a. ring_mul hecke_alg
                       (ring_sub hecke_alg (hecke_gen s)
                         (ring_of_int hecke_alg (eisenstein_system p s))) a)
               l (ring_1 hecke_alg)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb")) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:mg_jzero_class`; `n:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW th);
                   MATCH_MP MODULE_SMUL_ID th]);
    MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator at a prime r that does not divide p is T_r = t_r +     *)
(* (1 + r): if a * c = T_r y for classes a, y, c, in the form                *)
(* a / T_r y * c = 1, then a * c / y^(1 + r) = t_r y.                        *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_OPERATOR_QUADRATIC =
  let lemma = prove
   (`!(G:A group) a t q.
        abelian_group G /\ a IN group_carrier G /\ t IN group_carrier G /\
        q IN group_carrier G /\
        group_mul G (group_mul G a (group_inv G t)) q = group_id G
        ==> group_mul G a q = t`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `group_mul G (a:A) q`; `t:A`]
      GROUP_DIV_EQ_ID) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[GROUP_INV]) in
  prove
   (`!(k:A ring) (h:real->A) p r a y c.
        field k /\ prime r /\ ~(r divides p) /\
        a IN group_carrier (jzero k h p) /\
        y IN group_carrier (jzero k h p) /\
        c IN group_carrier (jzero k h p) /\
        group_mul (jzero k h p)
         (group_mul (jzero k h p) a
           (group_inv (jzero k h p)
             (hecke_module_bar k h p (hecke_gen r) y))) c =
        group_id (jzero k h p)
        ==> group_div (jzero k h p) (group_mul (jzero k h p) a c)
                      (group_pow (jzero k h p) y (1 + r)) =
            hecke_module_bar k h p
             (ring_sub hecke_alg (hecke_gen r)
               (ring_of_int hecke_alg (eisenstein_system p r))) y`,
    REPEAT GEN_TAC THEN INTRO_TAC "fk pr nd ac yc cc eq" THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      MODULE_HECKE_MODULE_BAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    SUBGOAL_THEN
     `hecke_gen r IN ring_carrier hecke_alg /\
      ring_of_int hecke_alg (eisenstein_system p r) IN
      ring_carrier hecke_alg`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_INT] THEN
      ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_module_bar (k:A ring) h p (hecke_gen r) y IN
      group_carrier (jzero k h p)`
    ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                   MATCH_MP MODULE_OF_INT_SMUL th]) THEN
    ASM_SIMP_TAC[EISENSTEIN_SYSTEM_OF_NOT_DVD; INT_OF_NUM_ADD;
                 GROUP_NPOW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a class y killed by n the classes killed by n that are orthogonal to  *)
(* y under the pairing e are closed under the group operations.              *)
(* ------------------------------------------------------------------------- *)

let JZERO_WEIL_PAIRING_ORTHOGONAL = prove
 (`!(k:A ring) (h:real->A) p n e y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0) /\
        curve_divisorial_weil_pairing
          (k,modular_function_field_bar k h p) (laurent_const k) n e /\
        y IN group_carrier (jzero k h p) /\
        group_pow (jzero k h p) y n = group_id (jzero k h p)
        ==> e (group_id (jzero k h p)) y = ring_1 k /\
            (!u. u IN group_carrier (jzero k h p) /\
                 group_pow (jzero k h p) u n = group_id (jzero k h p) /\
                 e u y = ring_1 k
                 ==> e (group_inv (jzero k h p) u) y = ring_1 k) /\
            (!u v. u IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) u n = group_id (jzero k h p) /\
                   v IN group_carrier (jzero k h p) /\
                   group_pow (jzero k h p) v n = group_id (jzero k h p) /\
                   e u y = ring_1 k /\ e v y = ring_1 k
                   ==> e (group_mul (jzero k h p) u v) y = ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`;
                 `e:mg_jzero_class->mg_jzero_class->A`]
    JZERO_WEIL_PAIRING_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`]
    JZERO_TORSION_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) p`; `k:A ring`;
    `e:mg_jzero_class->mg_jzero_class->A`;
    `{x | x IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
          group_pow (jzero k h p) x n = group_id (jzero k h p)}`;
    `y:mg_jzero_class`] PAIRING_LEFT_ORTHOGONAL) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two tools for the products of operators: the term ITLIST t l x of the     *)
(* definition, and the facts that it is a class killed by n when x is one    *)
(* (for the variables k, h, p, S0, n of the statements below).               *)
(* ------------------------------------------------------------------------- *)

let mg_ecd_itl =
  let tm =
   `ITLIST (\s y. hecke_module_bar (k:A ring) (h:real->A) p
                    (ring_sub hecke_alg (hecke_gen s)
                      (ring_of_int hecke_alg (eisenstein_system p s))) y)
           (l:num list) (x:mg_jzero_class)` in
  fun l x -> vsubst [l,`l:num list`; x,`x:mg_jzero_class`] tm;;

let mg_ecd_itlist_tac l x =
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `S0:num->bool`; l]
    JZERO_EISENSTEIN_ITLIST_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC x (CONJUNCT1 th)) THEN
    MP_TAC(SPECL [x; `n:num`] (CONJUNCT1(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC;;

(* ========================================================================= *)
(* The filtration: subgroups, increasing, mapped to themselves by the        *)
(* automorphisms of k, trivial at 0.                                         *)
(* ========================================================================= *)

let JZERO_EISENSTEIN_DUAL_FILTRATION_SUBGROUP = prove
 (`!(k:A ring) (h:real->A) p S0 n d.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0)
        ==> jzero_eisenstein_dual_filtration k h p S0 n d
            subgroup_of jzero k h p`,
  let lv = `l:num list` and xv = `x:mg_jzero_class`
  and ev = `e:mg_jzero_class->mg_jzero_class->A` in
  let orth_tac =
    MAP_EVERY X_GEN_TAC [lv; xv; ev] THEN STRIP_TAC THEN
    mg_ecd_itlist_tac lv xv THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`; ev;
                   mg_ecd_itl lv xv] JZERO_WEIL_PAIRING_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`]
    JZERO_TORSION_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM;
              IN_JZERO_EISENSTEIN_DUAL_FILTRATION; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "xinv")
     (LABEL_TAC "xmul"))))) THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    REWRITE_TAC[GROUP_POW_ID];
    orth_tac THEN SIMP_TAC[];
    X_GEN_TAC `u:mg_jzero_class` THEN INTRO_TAC "uc ut du" THEN
    REMOVE_THEN "xinv" (MP_TAC o SPEC `u:mg_jzero_class`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    orth_tac THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "du" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:mg_jzero_class`; `v:mg_jzero_class`] THEN
    INTRO_TAC "uc ut du vc vt dv" THEN
    REMOVE_THEN "xmul"
     (MP_TAC o SPECL [`u:mg_jzero_class`; `v:mg_jzero_class`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    orth_tac THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "du" MATCH_MP_TAC; USE_THEN "dv" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* A product of d + 1 operators is a product of d operators after one        *)
(* operator, and that operator maps the classes killed by n to such classes. *)

let JZERO_EISENSTEIN_DUAL_FILTRATION_MONO = prove
 (`!(k:A ring) (h:real->A) p S0 n d.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> jzero_eisenstein_dual_filtration k h p S0 n d SUBSET
            jzero_eisenstein_dual_filtration k h p S0 n (SUC d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_JZERO_EISENSTEIN_DUAL_FILTRATION] THEN
  X_GEN_TAC `u:mg_jzero_class` THEN INTRO_TAC "uc ut du" THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`l:num list`; `x:mg_jzero_class`;
    `e:mg_jzero_class->mg_jzero_class->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `1`] LIST_APPEND_SPLIT_LENGTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:num list` (X_CHOOSE_THEN `l2:num list`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ALL_APPEND]) THEN
  SUBGOAL_THEN `LENGTH (l1:num list) = d` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [LENGTH_APPEND]) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST_APPEND] THEN
  mg_ecd_itlist_tac `l2:num list` `x:mg_jzero_class` THEN
  USE_THEN "du" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A pairing of the level n exists and is nondegenerate on the left.         *)

let JZERO_EISENSTEIN_DUAL_FILTRATION_ZERO = prove
 (`!(k:A ring) (h:real->A) p S0 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0)
        ==> jzero_eisenstein_dual_filtration k h p S0 n 0 =
            {group_id (jzero k h p)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_SING; IN_JZERO_EISENSTEIN_DUAL_FILTRATION] THEN
    X_GEN_TAC `u:mg_jzero_class` THEN INTRO_TAC "uc ut du" THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
    ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`]
      MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:mg_jzero_class->mg_jzero_class->A`) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`;
                   `e:mg_jzero_class->mg_jzero_class->A`]
      JZERO_WEIL_PAIRING_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:mg_jzero_class` THEN STRIP_TAC THEN
    REMOVE_THEN "du" (MP_TAC o SPECL
     [`[]:num list`; `y:mg_jzero_class`;
      `e:mg_jzero_class->mg_jzero_class->A`]) THEN
    ASM_REWRITE_TAC[ALL; LENGTH; ITLIST];
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_SUBGROUP THEN
    ASM_REWRITE_TAC[]]);;

(* For an automorphism a of k and u in the set of index d: a class x killed  *)
(* by n is a x1, and pi (a x1) = a (pi x1), so e (a u) (pi x) =              *)
(* a (e u (pi x1)) = a 1 = 1.                                                *)

let JZERO_EISENSTEIN_DUAL_FILTRATION_GALOIS = prove
 (`!(k:A ring) (h:real->A) p S0 n d a u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0) /\
        a IN group_carrier (galois_group(subfield_generated k {},k) I) /\
        u IN jzero_eisenstein_dual_filtration k h p S0 n d
        ==> mg_jzero_act k a u IN
            jzero_eisenstein_dual_filtration k h p S0 n d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_JZERO_EISENSTEIN_DUAL_FILTRATION] THEN
  INTRO_TAC "ac cz ge hh pz nz ag uc ut du" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`]
    JZERO_TORSION_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A->A`; `u:mg_jzero_class`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`l:num list`; `x:mg_jzero_class`;
    `e:mg_jzero_class->mg_jzero_class->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`;
                 `e:mg_jzero_class->mg_jzero_class->A`]
    JZERO_WEIL_PAIRING_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A->A` o el 5 o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "surj semi a1" THEN
  SUBGOAL_THEN
   `?x1. x1 IN group_carrier (jzero (k:A ring) h p) /\
         group_pow (jzero k h p) x1 n = group_id (jzero k h p) /\
         mg_jzero_act k a x1 = x`
  (X_CHOOSE_THEN `x1:mg_jzero_class` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THENL
   [USE_THEN "surj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `S0:num->bool`;
                 `l:num list`] JZERO_EISENSTEIN_ITLIST_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "ic it ig" THEN
  SUBGOAL_THEN
   (mk_eq(mg_ecd_itl `l:num list` `mg_jzero_act (k:A ring) a x1`,
          mk_comb(`mg_jzero_act (k:A ring) a`,
                  mg_ecd_itl `l:num list` `x1:mg_jzero_class`)))
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "ig" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`e:mg_jzero_class->mg_jzero_class->A`,
           [`mg_jzero_act (k:A ring) a u`;
            mk_comb(`mg_jzero_act (k:A ring) a`,
                    mg_ecd_itl `l:num list` `x1:mg_jzero_class`)]),
          mk_comb(`a:A->A`,
           list_mk_comb(`e:mg_jzero_class->mg_jzero_class->A`,
            [`u:mg_jzero_class`;
             mg_ecd_itl `l:num list` `x1:mg_jzero_class`]))))
  SUBST1_TAC THENL
   [USE_THEN "semi" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "du" (MP_TAC o SPECL
   [`l:num list`; `x1:mg_jzero_class`;
    `e:mg_jzero_class->mg_jzero_class->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "a1" ACCEPT_TAC);;

(* The second half of the proof of the relation below, as a tactic: the      *)
(* facts on f and on the pairing e are in place (labels xs, xg, qa, du, f1   *)
(* to f6, surj, semi, frob), lv is the list l and wv the class pi x2.        *)

let mg_ecd_quadratic_tac lv ev actf wv =
  let x1v = `x1:mg_jzero_class` and x2v = `x2:mg_jzero_class`
  and v1 = `v1:mg_jzero_class` and v2 = `v2:mg_jzero_class` in
  SUBGOAL_THEN
   `?x1. x1 IN group_carrier (jzero (k:A ring) h p) /\
         group_pow (jzero k h p) x1 n = group_id (jzero k h p) /\
         mg_jzero_act k f x1 = x`
  (X_CHOOSE_THEN x1v STRIP_ASSUME_TAC) THENL
   [USE_THEN "surj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?x2. x2 IN group_carrier (jzero (k:A ring) h p) /\
         group_pow (jzero k h p) x2 n = group_id (jzero k h p) /\
         mg_jzero_act k f x2 = x1`
  (X_CHOOSE_THEN x2v STRIP_ASSUME_TAC) THENL
   [USE_THEN "surj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  mg_ecd_itlist_tac lv x2v THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `S0:num->bool`; lv]
    JZERO_EISENSTEIN_ITLIST_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ig" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN (mk_eq(mk_comb(actf,wv),mg_ecd_itl lv x1v))
  (LABEL_TAC "aw") THENL
   [USE_THEN "ig" (MP_TAC o SPECL [`f:A->A`; x2v]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(mk_comb(actf,mg_ecd_itl lv x1v),
          mg_ecd_itl lv `x:mg_jzero_class`))
  (LABEL_TAC "aaw") THENL
   [USE_THEN "ig" (MP_TAC o SPECL [`f:A->A`; x1v]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "qa" (MP_TAC o SPEC wv) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "qw")] THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) p`; `k:A ring`; ev;
    `{x | x IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
          group_pow (jzero k h p) x n = group_id (jzero k h p)}`;
    actf; `r:num`; `u:mg_jzero_class`; wv]
   PAIRING_QUADRATIC_ORTHOGONAL) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC v1 THEN STRIP_TAC THEN
      USE_THEN "xg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [v1; v2] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       (mk_eq(list_mk_comb(ev,[mk_comb(actf,v1); mk_comb(actf,v2)]),
              mk_comb(`f:A->A`,list_mk_comb(ev,[v1; v2]))))
      SUBST1_TAC THENL
       [USE_THEN "semi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "frob" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; USE_THEN "f4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REMOVE_THEN "qw" SUBST1_TAC THEN REMOVE_THEN "aw" SUBST1_TAC THEN
      REMOVE_THEN "du" (MP_TAC o SPECL [`CONS (r:num) l`; x1v; ev]) THEN
      ASM_REWRITE_TAC[ALL; LENGTH; ITLIST]];
    ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* THE RELATION. Let f be an automorphism of k that raises the n-th roots of *)
(* unity to the power r, r a prime outside S0 that does not divide p, with   *)
(* f (f x) / T_r (f x) * x^r = 1 on the classes killed by n. Then            *)
(*   Q x = f (f x) * x^r / (f x)^(1 + r) = t_r (f x)                         *)
(* on these classes, and Q maps the set of index d + 1 into the set of index *)
(* d: for u in the former, a product pi of d operators and x killed by n     *)
(* take x = f x1, x1 = f x2 and w = pi x2; then f (f w) = pi x and           *)
(* Q w = t_r (pi x1), a product of d + 1 operators at x1, so e u (Q w) = 1   *)
(* and the quadratic adjoint gives e (Q u) (pi x) = 1.                       *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_DUAL_FILTRATION_QUADRATIC = prove
 (`!(k:A ring) (h:real->A) p S0 n d f r u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0) /\
        f IN group_carrier (galois_group(subfield_generated k {},k) I) /\
        prime r /\ ~(r divides p) /\ ~(r IN S0) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> f z = ring_pow k z r) /\
        (!x. x IN group_carrier (jzero k h p) /\
             group_pow (jzero k h p) x n = group_id (jzero k h p)
             ==> group_mul (jzero k h p)
                  (group_mul (jzero k h p)
                    (mg_jzero_act k f (mg_jzero_act k f x))
                    (group_inv (jzero k h p)
                      (hecke_module_bar k h p (hecke_gen r)
                        (mg_jzero_act k f x))))
                  (group_pow (jzero k h p) x r) =
                 group_id (jzero k h p)) /\
        u IN jzero_eisenstein_dual_filtration k h p S0 n (SUC d)
        ==> group_div (jzero k h p)
             (group_mul (jzero k h p)
               (mg_jzero_act k f (mg_jzero_act k f u))
               (group_pow (jzero k h p) u r))
             (group_pow (jzero k h p) (mg_jzero_act k f u) (1 + r))
            IN jzero_eisenstein_dual_filtration k h p S0 n d`,
  let lv = `l:num list` and ev = `e:mg_jzero_class->mg_jzero_class->A`
  and actf = `mg_jzero_act (k:A ring) f` in
  let wv = mg_ecd_itl lv `x2:mg_jzero_class` in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_JZERO_EISENSTEIN_DUAL_FILTRATION] THEN
  INTRO_TAC "ac cz ge hh pz nz fg pr nd rs frob quad uc ut du" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`]
    JZERO_TORSION_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xs")
   (LABEL_TAC "xg" o SPEC `f:A->A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (jzero (k:A ring) h p) /\
        group_pow (jzero k h p) x n = group_id (jzero k h p)
        ==> group_div (jzero k h p)
             (group_mul (jzero k h p)
               (mg_jzero_act k f (mg_jzero_act k f x))
               (group_pow (jzero k h p) x r))
             (group_pow (jzero k h p) (mg_jzero_act k f x) (1 + r)) =
            hecke_module_bar k h p
             (ring_sub hecke_alg (hecke_gen r)
               (ring_of_int hecke_alg (eisenstein_system p r)))
             (mg_jzero_act k f x)`
  (LABEL_TAC "qa") THENL
   [X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `mg_jzero_act (k:A ring) f x IN group_carrier (jzero k h p) /\
      group_pow (jzero k h p) (mg_jzero_act k f x) n =
      group_id (jzero k h p)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "xg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `mg_jzero_act (k:A ring) f (mg_jzero_act k f x) IN
      group_carrier (jzero k h p) /\
      group_pow (jzero k h p) (mg_jzero_act k f (mg_jzero_act k f x)) n =
      group_id (jzero k h p)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "xg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC JZERO_EISENSTEIN_OPERATOR_QUADRATIC THEN
    ASM_SIMP_TAC[GROUP_POW] THEN
    USE_THEN "quad" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mg_jzero_act (k:A ring) f u IN group_carrier (jzero k h p) /\
    group_pow (jzero k h p) (mg_jzero_act k f u) n =
    group_id (jzero k h p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "xg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `mg_jzero_act (k:A ring) f (mg_jzero_act k f u) IN
    group_carrier (jzero k h p) /\
    group_pow (jzero k h p) (mg_jzero_act k f (mg_jzero_act k f u)) n =
    group_id (jzero k h p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "xg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (jzero k h p)
     (group_mul (jzero k h p)
       (mg_jzero_act (k:A ring) f (mg_jzero_act k f u))
       (group_pow (jzero k h p) u r))
     (group_pow (jzero k h p) (mg_jzero_act k f u) (1 + r)) IN
    {x | x IN group_carrier (jzero k h p) /\
         group_pow (jzero k h p) x n = group_id (jzero k h p)}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM];
        MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [lv; `x:mg_jzero_class`; ev] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`; ev]
    JZERO_WEIL_PAIRING_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "f1" (el 0 cs) THEN LABEL_TAC "f3" (el 1 cs) THEN
    LABEL_TAC "f4" (el 2 cs) THEN LABEL_TAC "f5" (el 3 cs) THEN
    LABEL_TAC "f6" (el 4 cs) THEN MP_TAC(SPEC `f:A->A` (el 5 cs))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "surj semi f1k" THEN
  mg_ecd_quadratic_tac lv ev actf wv);;

(* ========================================================================= *)
(* The chain of the partner of the Eisenstein part of J[q^m]. The partner    *)
(* is the union of the sets of the filtration and is finite, so it is one    *)
(* of them: a subgroup, mapped to itself by the automorphisms of k, of       *)
(* exponent a power of q; GROUP_ACTION_CHARACTER_CHAIN applies to the        *)
(* filtration, with the cyclotomic character modulo q and, for every         *)
(* automorphism, the generator f and the prime r of                          *)
(* JZERO_FROBENIUS_GENERATOR.                                                *)
(* ========================================================================= *)

let JZERO_EISENSTEIN_DUAL_PART_CHAIN =
  let filv =
   `jzero_eisenstein_dual_filtration (k:A ring) (h:real->A) p {p,q}
     (q EXP m)`
  and wpv =
   `jzero_eisenstein_dual_part (k:A ring) (h:real->A) p {p,q} (q EXP m)`
  and torv =
   `{y | y IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
         group_pow (jzero k h p) y (q EXP m) = group_id (jzero k h p)}` in
  let setup_tac =
    REPEAT GEN_TAC THEN INTRO_TAC "ac cz ge hh pp pq qp qd" THEN
    REWRITE_TAC[jzero_cyclotomic_chain] THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(q EXP m = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      JZERO_EISENSTEIN_SETTING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `q:num`]
      QBAR_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_NZ]; INTRO_TAC "c1 cm"] THEN
    SUBGOAL_THEN (mk_comb(`FINITE:(mg_jzero_class->bool)->bool`,wpv))
    (LABEL_TAC "wf") THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC torv THEN CONJ_TAC THENL
       [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_JZERO_EISENSTEIN_DUAL_PART] THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_exists(`d0:num`,mk_eq(wpv,mk_comb(filv,`d0:num`))))
    (X_CHOOSE_THEN `d0:num` (LABEL_TAC "wd")) THENL
     [MP_TAC(ISPECL [filv; wpv] FINITE_SUBSET_INCREASING_UNION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[JZERO_EISENSTEIN_DUAL_PART_FILTRATION] THEN
        GEN_TAC THEN MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_MONO THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d0:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SUBSET; JZERO_EISENSTEIN_DUAL_PART_FILTRATION] THEN
        MESON_TAC[]];
      ALL_TAC]
  and generator_tac =
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`;
                  `a:A->A`] JZERO_FROBENIUS_GENERATOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` (X_CHOOSE_THEN `i:num`
     (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `r:num` MP_TAC)))) THEN
    INTRO_TAC "fg pr rp rq cr cf ca ax frob quad" THEN
    MAP_EVERY EXISTS_TAC [`f:A->A`; `i:num`; `j:num`; `&r:int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`d:num`; `x:mg_jzero_class`] THEN
      REWRITE_TAC[IN_JZERO_EISENSTEIN_DUAL_FILTRATION] THEN STRIP_TAC THEN
      USE_THEN "ax" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`d:num`; `x:mg_jzero_class`] THEN DISCH_TAC THEN
      REWRITE_TAC[INT_OF_NUM_ADD; GROUP_NPOW] THEN
      MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_QUADRATIC THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]] in
  prove
   (`!(k:A ring) (h:real->A) p q m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\ q divides p - 1
        ==> ?n wc. jzero_cyclotomic_chain k h p q n wc
                    (jzero_eisenstein_dual_part k h p {p,q} (q EXP m))`,
    setup_tac THEN
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (k:A ring) {},k) I`;
      `jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
      `cyclotomic_character (k:A ring) q`; `q:num`; filv]
     GROUP_ACTION_CHARACTER_CHAIN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
          JZERO_GALOIS_GROUP_MODULE_GEN) THEN
        ASM_REWRITE_TAC[group_module; FST] THEN SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
          JZERO_GALOIS_HECKE_CLAUSES) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_ZERO THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `d:num` THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_SUBGROUP THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_MONO THEN
          ASM_REWRITE_TAC[];
          MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN
          STRIP_TAC THEN
          MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_GALOIS THEN
          ASM_REWRITE_TAC[]];
        generator_tac];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC wpv) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "wd" SUBST1_TAC THEN
        MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_SUBGROUP THEN
        ASM_REWRITE_TAC[];
        USE_THEN "wf" ACCEPT_TAC;
        REWRITE_TAC[JZERO_EISENSTEIN_DUAL_PART_FILTRATION];
        X_GEN_TAC `x:mg_jzero_class` THEN
        REWRITE_TAC[IN_JZERO_EISENSTEIN_DUAL_PART] THEN STRIP_TAC THEN
        EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
        USE_THEN "wd" SUBST1_TAC THEN
        MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN
        STRIP_TAC THEN
        MATCH_MP_TAC JZERO_EISENSTEIN_DUAL_FILTRATION_GALOIS THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_eisenstein_chain_dual_saved_interface;;
type_invention_error := mg_eisenstein_chain_dual_saved_tie;;
