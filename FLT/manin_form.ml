(* ========================================================================= *)
(* Manin symbols and the intersection form on the parabolic classes of the   *)
(* subgroups of finite index of the modular group.                           *)
(*                                                                           *)
(* Let gm be a subgroup of SL2(Z) containing -I, M a module, and W =         *)
(* sl2_coset_module gm M the module of the functions on gm\SL2(Z) with       *)
(* values in M, on which SL2(Z) acts by translation; S = sl2_s and U = S T   *)
(* are the generators of orders 2 and 3 of PSL2(Z). The file                 *)
(* FLT/manin_symbols.ml presents the homomorphisms of gm as the              *)
(* quotient W/(W^S + W^U), by w |-> u_w = sl2_coset_hom gm M w. This file    *)
(* has the dual side (Manin, Parabolic points and zeta functions of modular  *)
(* curves, 1972; Merel, Universal Fourier expansions of modular forms,       *)
(* 1994): the Manin symbols                                                  *)
(*                                                                           *)
(*      manin_symbols gm M = {c in W | c + S c = 0, c + U c + U U c = 0},    *)
(*                                                                           *)
(* the map iota = manin_symbol_hom gm M from them onto the parabolic         *)
(* homomorphisms gm -> M (period_parabolic_homs gm M: the homomorphisms      *)
(* that vanish on the elements of trace 2 and -2), the pairing               *)
(*                                                                           *)
(*      <c, w> = group_coset_pairing G h l c w = sum over h\G of c(x) w(x)   *)
(*                                                                           *)
(* of coset functions with values in a commutative ring l, and the form      *)
(*                                                                           *)
(*      manin_form l gm x y = <c, w>     for iota c = x and u_w = y          *)
(*                                                                           *)
(* on the parabolic homomorphisms gm -> l: the intersection form of the      *)
(* modular curve of gm in terms of Manin symbols. The file proves:           *)
(*                                                                           *)
(*   For a group G, a subgroup h and a commutative ring l (the coset         *)
(*   functions are group_coinduced G h (ring_module l) (\y x. x)):           *)
(*                                                                           *)
(*   group_coset_pairing, GROUP_COSET_PAIRING_CLAUSES, _LINEAR, _ACTION,     *)
(*   _PUSHFORWARD                                                            *)
(*       the pairing is symmetric and bilinear, <a c, a w> = <c, w> for a in *)
(*       G, and for h' inside h the pushforward (the sum over the fibres of  *)
(*       h'\G -> h\G) is adjoint to the inclusion of the coset functions.    *)
(*   group_coset_delta, GROUP_COSET_PAIRING_DELTA,                           *)
(*   GROUP_COSET_DELTA_EXPANSION, GROUP_COSET_PAIRING_NONDEGENERATE,         *)
(*   GROUP_COSET_PAIRING_RIESZ                                               *)
(*       the pairing with the indicator function of the coset h a is the     *)
(*       evaluation at a; the pairing is nondegenerate, and for h of finite  *)
(*       index every linear form on the coset functions is <c, .> for one c  *)
(*       (expand in the indicator functions).                                *)
(*   PID_GROUP_COINDUCED_FINITE_BASIS, PID_GROUP_COINDUCED_RETRACTION,       *)
(*   PID_GROUP_COSET_PAIRING_DOUBLE_ANNIHILATOR                              *)
(*       over a principal ideal domain l and for h of finite index: the      *)
(*       coset functions have a finite basis, a saturated submodule n is the *)
(*       image of a retraction p, and n contains every w orthogonal to the   *)
(*       orthogonal complement of n (the forms v |-> v(a) - (p v)(a) are     *)
(*       pairings with functions orthogonal to n).                           *)
(*                                                                           *)
(*   For a subgroup gm of SL2(Z) containing -I and a module M:               *)
(*                                                                           *)
(*   manin_symbols, manin_symbol_cocycle, MANIN_SYMBOL_COCYCLE,              *)
(*   MANIN_SYMBOLS_OF_COCYCLE                                                *)
(*       for a Manin symbol c the crossed homomorphism z of SL2(Z) in W      *)
(*       with z(S) = z(U) = c vanishes at -I and at the powers of T, and     *)
(*       every crossed homomorphism that vanishes at T and at -I is of this  *)
(*       form, with c its value at S.                                        *)
(*   manin_symbol_hom, MANIN_SYMBOL_HOM_PARABOLIC,                           *)
(*   SL2_PARABOLIC_POTENTIAL_EXISTS, MANIN_SYMBOL_HOM_SURJECTIVE,            *)
(*   IMAGE_MANIN_SYMBOL_HOM                                                  *)
(*       iota(c) = (x |-> z x 1) is a parabolic homomorphism of gm (an       *)
(*       element of trace 2 or -2 is conjugate to a power of T or to its     *)
(*       negative: SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR), and the   *)
(*       image of iota is exactly period_parabolic_homs gm M: a parabolic x  *)
(*       has a potential p on SL2(Z), with p(y a) = x(y) + p(a) for y in gm  *)
(*       and p(a T) = p(a), defined on each double coset gm r <T> by         *)
(*       p(y r T^n) = x(y), and c(h) = p(h S) - p(h) is a Manin symbol with  *)
(*       iota(c) = x. No hypothesis on M, none on the index of gm.           *)
(*                                                                           *)
(*   For gm of finite index containing -I and a commutative ring l without   *)
(*   elements of additive order 2 or 3 (v + v = 0 or v + v + v = 0 only for  *)
(*   v = 0):                                                                 *)
(*                                                                           *)
(*   MANIN_SYMBOLS_ORTHOGONAL, MANIN_SYMBOLS_PAIRING_HOM,                    *)
(*   MANIN_SYMBOLS_EQ_ORTHOGONAL                                             *)
(*       a Manin symbol is orthogonal to W^S + W^U (2 <c, w> = 0 for S w =   *)
(*       w, 3 <c, w> = 0 for U w = w), so that <c, w> depends on u_w only;   *)
(*       and the Manin symbols are exactly the coset functions orthogonal    *)
(*       to W^S + W^U (pair with w + S w and with w + U w + U U w; this      *)
(*       direction for every l).                                             *)
(*   MANIN_SYMBOL_HOM_SIX, MANIN_SYMBOLS_PAIRING_SIX,                        *)
(*   MANIN_SYMBOLS_PAIRING_ANTISYM                                           *)
(*       6 iota(c) = u_w for w = -(c + 2 U c) (six times the crossed         *)
(*       homomorphism of c minus the coboundary of -3 c has the value 0 at S *)
(*       and U w - w at U); hence 6 <c, w'> = -(<c, c'> + 2 <c, U c'>) when  *)
(*       u_w' = iota c', and <c, w'> = -<c', w> when u_w = iota c too.       *)
(*   manin_form, MANIN_FORM, MANIN_FORM_SYMBOLS, MANIN_FORM_LINEAR,          *)
(*   MANIN_FORM_ANTISYM                                                      *)
(*       manin_form l gm (iota c) (u_w) = <c, w> whenever u_w is parabolic   *)
(*       (independent of the choices by the lemmas before); the form is      *)
(*       bilinear and antisymmetric on the parabolic homomorphisms.          *)
(*   MANIN_SYMBOLS_DOUBLE_ANNIHILATOR, MANIN_FORM_NONDEGENERATE,             *)
(*   MANIN_FORM_INJECTIVE, MANIN_FORM_REPRESENTATION                         *)
(*       over a principal ideal domain l the form is unimodular: x |->       *)
(*       b(x, .) is a bijection of the parabolic homomorphisms onto their    *)
(*       dual. The kernel W^S + W^U of w |-> u_w is saturated, so a coset    *)
(*       function orthogonal to all Manin symbols has u_w = 0 (double        *)
(*       annihilator); with the antisymmetry this is the injectivity. The    *)
(*       coset functions with parabolic u_w form a saturated submodule: a    *)
(*       linear form on the parabolic homomorphisms extends through the      *)
(*       retraction to a linear form on W that vanishes on W^S + W^U, which  *)
(*       is <c, .> for a Manin symbol c, and the form is b(iota c, .).       *)
(*   MANIN_SYMBOL_HOM_TRANSFER, MANIN_FORM_TRANSFER                          *)
(*       for gm' inside gm (both of finite index, containing -I) the         *)
(*       pushforward of a Manin symbol of gm' is a Manin symbol of gm, iota  *)
(*       of it is the transfer of iota, and the transfer is adjoint to the   *)
(*       restriction: b(tr x', y) = b'(x', res y).                           *)
(*   MANIN_FORM_INTEGER_UNIMODULAR, MANIN_FORM_INTEGER_TRANSFER              *)
(*       the case l = integer_ring, each as one statement.                   *)
(*                                                                           *)
(* Some sections below are named by Theorem A (A1), (A2), (A5) and by the    *)
(* lemmas B1 to B7. That the parabolic homomorphisms with integer values are *)
(* free of finite rank is PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST               *)
(* (FLT/cohparabolicbasis.ml).                                               *)
(*                                                                           *)
(* The file needs:                                                           *)
(*   FLT/cohparabolic.ml    period_parabolic_homs (the definition and        *)
(*                               RING_MATRIX_TRACE_INTEGER_MAT2)             *)
(*   FLT/cohparanorm.ml     SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_        *)
(*                               FOUR, SL2_T_ZPOW                            *)
(*   Library/pidmodules.ml       PID_SATURATED_SUBMODULE_RETRACTION,         *)
(*                               PID_TORSION_FREE_FREE                       *)
(*   FLT/manin_symbols.ml   the coset functions, the sums over cosets        *)
(*                               and the presentation w |-> u_w              *)
(* ========================================================================= *)
(* Pruned for this repository: 80 of the 87 theorems of this file are kept.  *)

let manin_form_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohparabolic.ml";;
needs "FLT/cohparanorm.ml";;
needs "Library/pidmodules.ml";;
needs "FLT/manin_symbols.ml";;
type_invention_error := true;;

let manin_form_saved_interface = !the_interface;;
prioritize_int();;

(* ========================================================================= *)
(* SUMS OVER THE COSETS OF A SUBGROUP AND THE PAIRING OF COSET FUNCTIONS.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The chosen elements of the left cosets x h: the inverse of the chosen     *)
(* element of c lies in the coset h a exactly when c = a^-1 h.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSET_REPRESENTATIVE_INV = prove
 (`!(G:K group) h.
        h subgroup_of G
        ==> (!c. c IN {left_coset G x h | x | x IN group_carrier G}
                 ==> (@y. y IN c) IN group_carrier G /\
                     group_inv G (@y. y IN c) IN group_carrier G /\
                     (!a. a IN group_carrier G
                          ==> (group_mul G (group_inv G (@y. y IN c))
                                           (group_inv G a) IN h <=>
                               c = left_coset G (group_inv G a) h))) /\
            (!a. a IN group_carrier G
                 ==> group_mul G
                      (group_inv G (@y. y IN left_coset G (group_inv G a) h))
                      (group_inv G a) IN h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`]
          LEFT_COSET_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `p = @y:K. y IN left_coset G x h` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_INV];
    DISCH_TAC THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `left_coset G (group_inv G (a:K)) h`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `group_inv G (a:K)` THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:K` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over the cosets: they depend on the values on the group only, and    *)
(* the sum of a function that vanishes outside one coset h a is its value    *)
(* at a.                                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSET_SUM_EQ = prove
 (`!(G:K group) h (H:B group) f f'.
        h subgroup_of G /\ (!x. x IN group_carrier G ==> f x = f' x)
        ==> group_coset_sum G h H f = group_coset_sum G h H f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_coset_sum] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        GROUP_COSET_REPRESENTATIVE_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:K->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let GROUP_COSET_SUM_DELTA = prove
 (`!(G:K group) h (H:B group) f a.
        h subgroup_of G /\ a IN group_carrier G /\ f a IN group_carrier H /\
        (!y x. y IN h /\ x IN group_carrier G
               ==> f(group_mul G y x) = f x) /\
        (!x. x IN group_carrier G /\
             ~(group_mul G x (group_inv G a) IN h)
             ==> f x = group_id H)
        ==> group_coset_sum G h H f = f a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_coset_sum] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        GROUP_COSET_REPRESENTATIVE_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep" o CONJUNCT1) THEN
  TRANS_TAC EQ_TRANS
   `group_sum H {left_coset G x h | x | x IN group_carrier G}
      (\c:K->bool. if c = left_coset G (group_inv G a) h
                   then (f:K->B) a else group_id H)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `c:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "rep" (MP_TAC o SPEC `c:K->bool`) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `p = @y:K. y IN c` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `a:K`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `group_inv G (p:K) =
        group_mul G (group_mul G (group_inv G p) (group_inv G a)) a`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `group_inv G (a:K)` THEN ASM_SIMP_TAC[GROUP_INV]]);;

let GROUP_COSET_REPRESENTATIVE_CARRIER = prove
 (`!(G:K group) h.
        h subgroup_of G
        ==> !q. q IN {left_coset G x h | x | x IN group_carrier G}
                ==> group_inv G (@y. y IN q) IN group_carrier G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GROUP_COSET_REPRESENTATIVE_INV) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup h' of finite index in G has finite index in every subgroup h   *)
(* (the cosets u h' with u in h are among those of G).                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_LEFT_COSETS_SUBGROUP_GENERATED = prove
 (`!(G:K group) h h'.
        h subgroup_of G /\
        FINITE {left_coset G x h' | x | x IN group_carrier G}
        ==> FINITE {left_coset (subgroup_generated G h) u h' | u | u IN h}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED; SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The pairing of two functions on the cosets h x with values in a ring l:   *)
(* <c,w> = the sum over h\G of c(x) w(x). It is symmetric and bilinear, it   *)
(* is invariant under the action of G, the pushforward is adjoint to the     *)
(* inclusion of the coset functions, and for h of finite index it makes the  *)
(* module of the coset functions its own dual.                               *)
(* ------------------------------------------------------------------------- *)

let group_coset_pairing = new_definition
 `group_coset_pairing (G:K group) h (l:A ring) (c:K->A) (w:K->A) =
        group_coset_sum G h (ring_additive_group l)
                        (\x. ring_mul l (c x) (w x))`;;

let GROUP_COSET_PAIRING = prove
 (`!(G:K group) h (l:A ring) c w.
        group_coset_pairing G h l c w IN ring_carrier l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_coset_pairing; group_coset_sum] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 RING_ADDITIVE_GROUP)] THEN
  REWRITE_TAC[GROUP_SUM]);;

let GROUP_COSET_PAIRING_RING_SUM = prove
 (`!(G:K group) h (l:A ring) c w.
        FINITE {left_coset G x h | x | x IN group_carrier G}
        ==> group_coset_pairing G h l c w =
            ring_sum l {left_coset G x h | x | x IN group_carrier G}
              (\q. ring_mul l (c(group_inv G (@y. y IN q)))
                              (w(group_inv G (@y. y IN q))))`,
  SIMP_TAC[group_coset_pairing; group_coset_sum;
           GROUP_SUM_RING_ADDITIVE_GROUP]);;

let GROUP_COSET_PAIRING_POINTWISE = prove
 (`!(G:K group) h (l:A ring) c w w' a.
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        (!x. x IN group_carrier G
             ==> c x IN ring_carrier l /\ w x IN ring_carrier l /\
                 w' x IN ring_carrier l) /\
        a IN ring_carrier l
        ==> group_coset_pairing G h l c w = group_coset_pairing G h l w c /\
            group_coset_pairing G h l c
             (RESTRICTION (group_carrier G)
                          (\x. ring_add l (w x) (w' x))) =
            ring_add l (group_coset_pairing G h l c w)
                       (group_coset_pairing G h l c w') /\
            group_coset_pairing G h l c
             (RESTRICTION (group_carrier G) (\x. ring_neg l (w x))) =
            ring_neg l (group_coset_pairing G h l c w) /\
            group_coset_pairing G h l c
             (RESTRICTION (group_carrier G) (\x. ring_0 l)) = ring_0 l /\
            group_coset_pairing G h l c
             (RESTRICTION (group_carrier G) (\x. ring_mul l a (w x))) =
            ring_mul l a (group_coset_pairing G h l c w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_COSET_REPRESENTATIVE_CARRIER) THEN
  ASM_SIMP_TAC[GROUP_COSET_PAIRING_RING_SUM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS
     `ring_sum l {left_coset G x h | x | x IN group_carrier G}
       (\q. ring_add l
             (ring_mul l ((c:K->A)(group_inv G (@y. y IN q)))
                         ((w:K->A)(group_inv G (@y. y IN q))))
             (ring_mul l (c(group_inv G (@y. y IN q)))
                         ((w':K->A)(group_inv G (@y. y IN q)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_ADD_LDISTRIB];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[RING_MUL]];
    TRANS_TAC EQ_TRANS
     `ring_sum l {left_coset G x h | x | x IN group_carrier G}
       (\q. ring_neg l
             (ring_mul l ((c:K->A)(group_inv G (@y. y IN q)))
                         ((w:K->A)(group_inv G (@y. y IN q)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_RNEG];
      MATCH_MP_TAC RING_SUM_NEG THEN ASM_SIMP_TAC[RING_MUL]];
    TRANS_TAC EQ_TRANS
     `ring_sum l {left_coset G x h | x | x IN group_carrier G}
       (\q:K->bool. ring_0 l:A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_RZERO];
      REWRITE_TAC[RING_SUM_0]];
    TRANS_TAC EQ_TRANS
     `ring_sum l {left_coset G x h | x | x IN group_carrier G}
       (\q. ring_mul l a
             (ring_mul l ((c:K->A)(group_inv G (@y. y IN q)))
                         ((w:K->A)(group_inv G (@y. y IN q)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC(RING_RULE
       `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r
                    ==> ring_mul r x (ring_mul r y z) =
                        ring_mul r y (ring_mul r x z)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]]]);;

let RING_MODULE_COMPONENTS = prove
 (`(!l:A ring. group_carrier(FST(ring_module l)) = ring_carrier l) /\
   (!l:A ring. group_id(FST(ring_module l)) = ring_0 l) /\
   (!l:A ring. group_inv(FST(ring_module l)) = ring_neg l) /\
   (!l:A ring. group_mul(FST(ring_module l)) = ring_add l) /\
   (!l:A ring. SND(ring_module l) = ring_mul l)`,
  REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP]);;

let IN_GROUP_COINDUCED_RING = prove
 (`!(G:K group) h (l:A ring) f.
        h subgroup_of G
        ==> (f IN group_carrier(FST(group_coinduced G h (ring_module l)
                                      (\y:K x:A. x))) <=>
             EXTENSIONAL (group_carrier G) f /\
             (!x. x IN group_carrier G ==> f x IN ring_carrier l) /\
             (!y x. y IN h /\ x IN group_carrier G
                    ==> f(group_mul G y x) = f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  REWRITE_TAC[RING_MODULE_COMPONENTS]);;

let GROUP_COSET_PAIRING_CLAUSES = prove
 (`!(G:K group) h (l:A ring).
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G}
        ==> (!c w. c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) /\
                   w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))
                   ==> group_coset_pairing G h l c w =
                       group_coset_pairing G h l w c) /\
            (!c w w'.
                   c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) /\
                   w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) /\
                   w' IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))
                   ==> group_coset_pairing G h l c
                        (group_mul (FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) w w') =
                       ring_add l (group_coset_pairing G h l c w)
                                  (group_coset_pairing G h l c w')) /\
            (!c w. c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) /\
                   w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))
                   ==> group_coset_pairing G h l c
                        (group_inv (FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) w) =
                       ring_neg l (group_coset_pairing G h l c w)) /\
            (!c. c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))
                 ==> group_coset_pairing G h l c
                      (group_id (FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))) =
                     ring_0 l) /\
            (!a c w.
                   a IN ring_carrier l /\
                   c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x))) /\
                   w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))
                   ==> group_coset_pairing G h l c
                        (SND(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)) a w) =
                       ring_mul l a (group_coset_pairing G h l c w))`,
  let tac tms =
    MP_TAC(ISPECL tms GROUP_COSET_PAIRING_POINTWISE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0]; STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING; RING_MODULE_COMPONENTS] THEN
  REPEAT STRIP_TAC THENL
   [tac [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`; `w:K->A`;
         `w:K->A`; `ring_0 (l:A ring)`];
    tac [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`; `w:K->A`;
         `w':K->A`; `ring_0 (l:A ring)`];
    tac [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`; `w:K->A`;
         `w:K->A`; `ring_0 (l:A ring)`];
    tac [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`; `c:K->A`;
         `c:K->A`; `ring_0 (l:A ring)`];
    tac [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`; `w:K->A`;
         `w:K->A`; `a:A`]]);;

let GROUP_COINDUCED_RING_OPERATIONS = prove
 (`!(G:K group) h (l:A ring).
        h subgroup_of G
        ==> group_id(FST(group_coinduced G h (ring_module l)
                           (\y:K x:A. x))) =
            RESTRICTION (group_carrier G) (\x. ring_0 l) /\
            (!f. group_inv(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x))) f =
                 RESTRICTION (group_carrier G) (\x. ring_neg l (f x))) /\
            (!f f'. group_mul(FST(group_coinduced G h (ring_module l)
                                    (\y:K x:A. x))) f f' =
                    RESTRICTION (group_carrier G)
                                (\x. ring_add l (f x) (f' x))) /\
            (!a f. SND(group_coinduced G h (ring_module l)
                         (\y:K x:A. x)) a f =
                   RESTRICTION (group_carrier G)
                               (\x. ring_mul l a (f x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  REWRITE_TAC[RING_MODULE_COMPONENTS]);;

let RING_MODULE_FST = prove
 (`!l:A ring. FST(ring_module l) = ring_additive_group l`,
  REWRITE_TAC[ring_module; FST]);;

let GROUP_COSET_PAIRING_ACTION = prove
 (`!(G:K group) h (l:A ring) c w a.
        h subgroup_of G /\ a IN group_carrier G /\
        c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x))) /\
        w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x)))
        ==> group_coset_pairing G h l (group_coinduced_action G a c)
                                      (group_coinduced_action G a w) =
            group_coset_pairing G h l c w`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(h:K->bool) subgroup_of G` THEN
  ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN STRIP_TAC THEN
  REWRITE_TAC[group_coset_pairing] THEN
  TRANS_TAC EQ_TRANS
   `group_coset_sum G h (ring_additive_group l)
     (group_coinduced_action G a
       (\x:K. ring_mul l ((c:K->A) x) ((w:K->A) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_COSET_SUM_EQ THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[group_coinduced_action; RESTRICTION];
    MATCH_MP_TAC GROUP_COSET_SUM_ACTION THEN
    ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP]]);;

let GROUP_COSET_PAIRING_PUSHFORWARD = prove
 (`!(G:K group) h h' (l:A ring) c w.
        h subgroup_of G /\ h' subgroup_of G /\ h' SUBSET h /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        FINITE {left_coset (subgroup_generated G h) u h' | u | u IN h} /\
        c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x))) /\
        w IN group_carrier(FST(group_coinduced G h' (ring_module l)
                                 (\y:K x:A. x)))
        ==> group_coset_pairing G h l c
             (group_coset_pushforward G h h' (FST(ring_module l)) w) =
            group_coset_pairing G h' l c w`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(h:K->bool) subgroup_of G` THEN
  ASM_CASES_TAC `(h':K->bool) subgroup_of G` THEN
  ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `h':K->bool`]
        GROUP_COSET_REPRESENTATIVE_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep") THEN
  SUBGOAL_THEN `!y:K. y IN h' ==> y IN h` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[group_coset_pairing; ring_module; FST] THEN
  TRANS_TAC EQ_TRANS
   `group_coset_sum G h (ring_additive_group l)
     (group_coset_pushforward G h h' (ring_additive_group l)
       (\x:K. ring_mul l ((c:K->A) x) ((w:K->A) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_COSET_SUM_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_COSET_PUSHFORWARD_EXPLICIT;
                 GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {left_coset (subgroup_generated G h) u h' | u | u IN h}
       (\q. ring_mul l ((c:K->A) x)
              ((w:K->A)(group_mul G (group_inv G (@y. y IN q)) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC `q:K->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC `q:K->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
    MATCH_MP_TAC GROUP_COSET_SUM_PUSHFORWARD THEN
    ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
                 RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The indicator function of the coset h a, and the pairing with it: the     *)
(* evaluation at a.                                                          *)
(* ------------------------------------------------------------------------- *)

let group_coset_delta = new_definition
 `group_coset_delta (G:K group) h (l:A ring) a =
        RESTRICTION (group_carrier G)
         (\x. if group_mul G x (group_inv G a) IN h
              then ring_1 l else ring_0 l)`;;

let GROUP_COSET_MEMBERSHIP_SYM = prove
 (`!(G:K group) h u v.
        h subgroup_of G /\ u IN group_carrier G /\ v IN group_carrier G
        ==> (group_mul G u (group_inv G v) IN h <=>
             group_mul G v (group_inv G u) IN h)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `group_mul G v (group_inv G u) =
      group_inv G (group_mul G (u:K) (group_inv G v))`
    SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    SUBGOAL_THEN
     `group_mul G u (group_inv G v) =
      group_inv G (group_mul G (v:K) (group_inv G u))`
    SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[IN_SUBGROUP_INV]]]);;

let GROUP_COSET_MEMBERSHIP_LMUL = prove
 (`!(G:K group) h y u.
        h subgroup_of G /\ y IN h /\ u IN group_carrier G
        ==> (group_mul G y u IN h <=> u IN h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
  SUBGOAL_THEN
   `(u:K) = group_mul G (group_inv G y) (group_mul G y u)`
  SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[IN_SUBGROUP_MUL;
                                            IN_SUBGROUP_INV]]);;

let GROUP_COSET_DELTA = prove
 (`!(G:K group) h (l:A ring) a.
        h subgroup_of G /\ a IN group_carrier G
        ==> group_coset_delta G h l a IN
            group_carrier(FST(group_coinduced G h (ring_module l)
                                (\y:K x:A. x))) /\
            (!x. x IN group_carrier G
                 ==> group_coset_delta G h l a x =
                     if group_mul G x (group_inv G a) IN h
                     then ring_1 l else ring_0 l) /\
            (!y. y IN h
                 ==> group_coset_delta G h l (group_mul G y a) =
                     group_coset_delta G h l a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:K. y IN h ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN
  REWRITE_TAC[group_coset_delta;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G y x) (group_inv G a) =
      group_mul G y (group_mul G (x:K) (group_inv G a))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_COSET_MEMBERSHIP_LMUL; GROUP_MUL; GROUP_INV];
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`; `group_mul G y (a:K)`]
          GROUP_COSET_MEMBERSHIP_SYM) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `x:K`; `a:K`]
          GROUP_COSET_MEMBERSHIP_SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G y a) (group_inv G x) =
      group_mul G y (group_mul G (a:K) (group_inv G x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_COSET_MEMBERSHIP_LMUL; GROUP_MUL; GROUP_INV]]);;

let GROUP_COSET_PAIRING_DELTA = prove
 (`!(G:K group) h (l:A ring) c a.
        h subgroup_of G /\ a IN group_carrier G /\
        c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x)))
        ==> group_coset_pairing G h l c (group_coset_delta G h l a) = c a`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(h:K->bool) subgroup_of G` THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `a:K`]
        GROUP_COSET_DELTA) THEN
  ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dx") (K ALL_TAC))) THEN
  STRIP_TAC THEN REWRITE_TAC[group_coset_pairing] THEN
  SUBGOAL_THEN `group_coset_delta G h (l:A ring) (a:K) a = ring_1 l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV; IN_SUBGROUP_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `h:K->bool`; `ring_additive_group (l:A ring)`;
    `\x:K. ring_mul l ((c:K->A) x) (group_coset_delta G h l a x)`; `a:K`]
   GROUP_COSET_SUM_DELTA) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_1];
      REMOVE_THEN "dx" (K ALL_TAC) THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation of coset functions at a point, and the expansion of a      *)
(* coset function in the indicator functions of the cosets.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_EVALUATION = prove
 (`!r (G:K group) h (M:B group#(A->B->B)) a.
        h subgroup_of G /\ module r M /\ a IN group_carrier G
        ==> group_homomorphism
             (FST(group_coinduced G h M (\y:K x:B. x)),FST M)
             (\f. f a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let GROUP_COSET_DELTA_EXPANSION = prove
 (`!(G:K group) h (l:A ring) w.
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x)))
        ==> group_sum (FST(group_coinduced G h (ring_module l)
                             (\y:K x:A. x)))
              {left_coset G x h | x | x IN group_carrier G}
              (\q. SND(group_coinduced G h (ring_module l) (\y:K x:A. x))
                     (w(group_inv G (@y. y IN q)))
                     (group_coset_delta G h l (group_inv G (@y. y IN q)))) =
            w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
             CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `w:K->A`]
        IN_GROUP_COINDUCED_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "rq" o
    MATCH_MP GROUP_COSET_REPRESENTATIVE_CARRIER) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`]
        GROUP_COSET_REPRESENTATIVE_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rep") (LABEL_TAC "rep0")) THEN
  SUBGOAL_THEN
   `!f:K->A. f IN group_carrier(FST(group_coinduced G h (ring_module l)
                                     (\y:K x:A. x)))
             ==> f IN EXTENSIONAL(group_carrier G)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN SIMP_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {left_coset G x h | x | x IN group_carrier G}
        ==> SND(group_coinduced G h (ring_module l) (\y:K x:A. x))
             ((w:K->A)(group_inv G (@y. y IN q)))
             (group_coset_delta G h l (group_inv G (@y. y IN q))) IN
            group_carrier(FST(group_coinduced G h (ring_module l)
                                (\y:K x:A. x)))`
  (LABEL_TAC "tm") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`;
      `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
      `SND(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`]
     MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_COSET_DELTA];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier G:K->bool` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
    `FST(ring_module (l:A ring))`; `\f:K->A. f (a:K)`;
    `{left_coset G x h | x | x IN group_carrier (G:K group)}`;
    `\q. SND(group_coinduced G h (ring_module l) (\y:K x:A. x))
           ((w:K->A)(group_inv G (@y. y IN q)))
           (group_coset_delta G h l (group_inv G (@y. y IN q)))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
      MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; MODULE_RING_MODULE];
      MATCH_MP_TAC GROUP_COINDUCED_EVALUATION THEN EXISTS_TAC `l:A ring` THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE];
      MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[o_DEF; GROUP_COINDUCED_RING_OPERATIONS] THEN
  REWRITE_TAC[ring_module; FST] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l {left_coset G x h | x | x IN group_carrier G}
     (\q. if q = left_coset G (group_inv G a) h
          then (w:K->A)(group_inv G
                          (@y. y IN left_coset G (group_inv G a) h))
          else ring_0 l)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`;
                   `group_inv G (@y:K. y IN q)`] GROUP_COSET_DELTA) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a:K` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `a:K`;
                   `group_inv G (@y:K. y IN q)`]
          GROUP_COSET_MEMBERSHIP_SYM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RING_MUL_RID];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  SUBGOAL_THEN
   `left_coset G (group_inv G (a:K)) h IN
    {left_coset G x h | x | x IN group_carrier G}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `group_inv G (a:K)` THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `group_inv G (@y:K. y IN left_coset G (group_inv G a) h) IN
    group_carrier G /\
    group_mul G (group_inv G (@y:K. y IN left_coset G (group_inv G a) h))
                (group_inv G a) IN h`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `p = group_inv G (@y:K. y IN left_coset G (group_inv G a) h)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:K) = group_mul G (group_mul G p (group_inv G a)) a`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairing is nondegenerate, and for h of finite index every linear form *)
(* on the coset functions is the pairing with one of them.                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSET_PAIRING_NONDEGENERATE = prove
 (`!(G:K group) h (l:A ring) c.
        h subgroup_of G /\
        c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x))) /\
        (!w. w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                      (\y:K x:A. x)))
             ==> group_coset_pairing G h l c w = ring_0 l)
        ==> c = group_id(FST(group_coinduced G h (ring_module l)
                               (\y:K x:A. x)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_COINDUCED_RING_OPERATIONS] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier G:K->bool` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`]
        IN_GROUP_COINDUCED_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `c:K->A`; `a:K`]
        GROUP_COSET_PAIRING_DELTA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_COSET_DELTA]);;

let GROUP_COSET_PAIRING_RIESZ = prove
 (`!(G:K group) h (l:A ring) f.
        h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        module_homomorphism l
         (group_coinduced G h (ring_module l) (\y:K x:A. x),ring_module l) f
        ==> ?c. c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                         (\y:K x:A. x))) /\
                !w. w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                             (\y:K x:A. x)))
                    ==> f w = group_coset_pairing G h l c w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
             CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fs")) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x)))
        ==> (f:(K->A)->A) x IN ring_carrier l`
  (LABEL_TAC "fc") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_MODULE_COMPONENTS];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "rq" o
    MATCH_MP GROUP_COSET_REPRESENTATIVE_CARRIER) THEN
  ABBREV_TAC
   `c = RESTRICTION (group_carrier G)
          (\a:K. (f:(K->A)->A) (group_coset_delta G h l a))` THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G
          ==> (c:K->A) a =
              (f:(K->A)->A)(group_coset_delta G h (l:A ring) a)`
  (LABEL_TAC "ca") THENL
   [EXPAND_TAC "c" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  EXISTS_TAC `c:K->A` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "c" THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `a:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_COSET_DELTA];
      MAP_EVERY X_GEN_TAC [`y:K`; `a:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_COSET_DELTA]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `w:K->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `w:K->A`]
        IN_GROUP_COINDUCED_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `w:K->A`]
        GROUP_COSET_DELTA_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  SUBGOAL_THEN
   `!q. q IN {left_coset G x h | x | x IN group_carrier G}
        ==> SND(group_coinduced G h (ring_module l) (\y:K x:A. x))
             ((w:K->A)(group_inv G (@y. y IN q)))
             (group_coset_delta G h l (group_inv G (@y. y IN q))) IN
            group_carrier(FST(group_coinduced G h (ring_module l)
                                (\y:K x:A. x)))`
  (LABEL_TAC "tm") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`;
      `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
      `SND(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`]
     MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_COSET_DELTA];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
    `FST(ring_module (l:A ring))`; `f:(K->A)->A`;
    `{left_coset G x h | x | x IN group_carrier (G:K group)}`;
    `\q. SND(group_coinduced G h (ring_module l) (\y:K x:A. x))
           ((w:K->A)(group_inv G (@y. y IN q)))
           (group_coset_delta G h l (group_inv G (@y. y IN q)))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
      MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; MODULE_RING_MODULE];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_MODULE_FST] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP;
               GROUP_COSET_PAIRING_RING_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[GROUP_COSET_DELTA; RING_MODULE_COMPONENTS] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[GROUP_COSET_DELTA]);;

(* ------------------------------------------------------------------------- *)
(* Over a principal ideal domain the module of the coset functions (h of     *)
(* finite index) has a finite basis, and every saturated submodule is the    *)
(* image of a retraction.                                                    *)
(* ------------------------------------------------------------------------- *)

let PID_GROUP_COINDUCED_FINITE_BASIS = prove
 (`!(G:K group) h (l:A ring).
        PID l /\ h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G}
        ==> ?b. FINITE b /\
                module_basis l
                 (group_coinduced G h (ring_module l) (\y:K x:A. x)) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
             CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(LABEL_TAC "rq" o
    MATCH_MP GROUP_COSET_REPRESENTATIVE_CARRIER) THEN
  MP_TAC(ISPECL
   [`l:A ring`;
    `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
    `SND(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`]
   PID_TORSION_FREE_FREE) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[PAIR]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[PAIR];
    REWRITE_TAC[finitely_generated_module] THEN REWRITE_TAC[PAIR] THEN
    EXISTS_TAC
     `IMAGE (\q. group_coset_delta G h (l:A ring)
                   (group_inv G (@y:K. y IN q)))
            {left_coset G x h | x | x IN group_carrier G}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[GROUP_COSET_DELTA];
      DISCH_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:A ring`;
        `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
        `SND(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
        `IMAGE (\q. group_coset_delta G h (l:A ring)
                      (group_inv G (@y:K. y IN q)))
               {left_coset G x h | x | x IN group_carrier G}`]
       MODULE_SPAN_SUBSET) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:K->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `w:K->A`]
          GROUP_COSET_DELTA_EXPANSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `w:K->A`]
          IN_GROUP_COINDUCED_RING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`;
      `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
      `SND(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`]
     MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(LABEL_TAC "sm" o last o CONJUNCTS) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:A ring`;
        `group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x)`;
        `IMAGE (\q. group_coset_delta G h (l:A ring)
                      (group_inv G (@y:K. y IN q)))
               {left_coset G x h | x | x IN group_carrier G}`]
       SUBMODULE_MODULE_SPAN) THEN
      ASM_REWRITE_TAC[SUBMODULE_GEN] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `q:K->bool` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "sm" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_SPAN_INC_CARRIER THEN
    ASM_SIMP_TAC[GROUP_COSET_DELTA] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `q:K->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `w:K->A` THEN
  ASM_SIMP_TAC[GROUP_COINDUCED_RING_OPERATIONS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "pw"))))) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `w:K->A`]
          IN_GROUP_COINDUCED_RING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier G:K->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    REMOVE_THEN "pw" (MP_TAC o SPEC `x:K`) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPEC
       `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`
       GROUP_ID) THEN
      ASM_SIMP_TAC[GROUP_COINDUCED_RING_OPERATIONS];
      EXISTS_TAC `ring_1 (l:A ring)` THEN
      SIMP_TAC[RING_1; RESTRICTION; RING_MUL_RZERO; RING_0] THEN
      ASM_SMT_TAC[integral_domain]]]);;

let PID_GROUP_COINDUCED_RETRACTION = prove
 (`!(G:K group) h (l:A ring) n.
        PID l /\ h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        submodule l (group_coinduced G h (ring_module l) (\y:K x:A. x)) n /\
        (!a x. a IN ring_carrier l /\ ~(a = ring_0 l) /\
               x IN group_carrier(FST(group_coinduced G h (ring_module l)
                                        (\y:K x:A. x))) /\
               SND(group_coinduced G h (ring_module l) (\y:K x:A. x)) a x
               IN n
               ==> x IN n)
        ==> ?p. module_homomorphism l
                 (group_coinduced G h (ring_module l) (\y:K x:A. x),
                  group_coinduced G h (ring_module l) (\y:K x:A. x)) p /\
                (!x. x IN group_carrier(FST(group_coinduced G h
                                        (ring_module l) (\y:K x:A. x)))
                     ==> p x IN n) /\
                (!x. x IN n ==> p x = x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`]
        PID_GROUP_COINDUCED_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(K->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:A ring`; `G:K group`; `h:K->bool`;
                 `ring_module (l:A ring)`]
        GROUP_COINDUCED_TRIVIAL_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
             CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`l:A ring`;
    `FST(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
    `SND(group_coinduced G h (ring_module (l:A ring)) (\y:K x:A. x))`;
    `b:(K->A)->bool`; `n:(K->A)->bool`]
   PID_SATURATED_SUBMODULE_RETRACTION) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The double annihilator: over a principal ideal domain a saturated         *)
(* submodule n of the coset functions (h of finite index) contains every w   *)
(* that is orthogonal to the orthogonal complement of n. (With the           *)
(* retraction p onto n, the linear forms v |-> v(a) - (p v)(a) are pairings  *)
(* with functions orthogonal to n.)                                          *)
(* ------------------------------------------------------------------------- *)

let PID_GROUP_COSET_PAIRING_DOUBLE_ANNIHILATOR = prove
 (`!(G:K group) h (l:A ring) n w.
        PID l /\ h subgroup_of G /\
        FINITE {left_coset G x h | x | x IN group_carrier G} /\
        submodule l (group_coinduced G h (ring_module l) (\y:K x:A. x)) n /\
        (!a x. a IN ring_carrier l /\ ~(a = ring_0 l) /\
               x IN group_carrier(FST(group_coinduced G h (ring_module l)
                                        (\y:K x:A. x))) /\
               SND(group_coinduced G h (ring_module l) (\y:K x:A. x)) a x
               IN n
               ==> x IN n) /\
        w IN group_carrier(FST(group_coinduced G h (ring_module l)
                                 (\y:K x:A. x))) /\
        (!c. c IN group_carrier(FST(group_coinduced G h (ring_module l)
                                      (\y:K x:A. x))) /\
             (!k. k IN n ==> group_coset_pairing G h l c k = ring_0 l)
             ==> group_coset_pairing G h l c w = ring_0 l)
        ==> w IN n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sat") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "orth"))))))) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`; `n:(K->A)->bool`]
        PID_GROUP_COINDUCED_RETRACTION) THEN
  ASM_REWRITE_TAC[] THEN REMOVE_THEN "sat" (K ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(K->A)->(K->A)` (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pn") (LABEL_TAC "pi")))) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "pc") (LABEL_TAC "pa")) (LABEL_TAC "ps")) THEN
  SUBGOAL_THEN
   `!k:K->A. k IN n
             ==> k IN group_carrier(FST(group_coinduced G h (ring_module l)
                                          (\y:K x:A. x)))`
  (LABEL_TAC "nw") THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:(K->A)->(K->A)) w = w`
   (fun th -> REMOVE_THEN "pn" (MP_TAC o SPEC `w:K->A`) THEN
              ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier G:K->bool` THEN
  SUBGOAL_THEN
   `(!f:K->A. f IN group_carrier(FST(group_coinduced G h (ring_module l)
                                      (\y:K x:A. x)))
              ==> f IN EXTENSIONAL(group_carrier G)) /\
    (!f:K->A x.
          f IN group_carrier(FST(group_coinduced G h (ring_module l)
                                   (\y:K x:A. x))) /\
          x IN group_carrier G
          ==> f x IN ring_carrier l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "we") (LABEL_TAC "wv")) THENL
   [ASM_SIMP_TAC[IN_GROUP_COINDUCED_RING] THEN SIMP_TAC[IN]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "we" MATCH_MP_TAC THEN USE_THEN "pc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "we" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `l:A ring`;
                 `\v:K->A. ring_sub l (v (a:K)) ((p:(K->A)->(K->A)) v a)`]
        GROUP_COSET_PAIRING_RIESZ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE; RING_MODULE_COMPONENTS] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:K->A` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN
  CONJ_TAC THEN USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`v:K->A`; `v':K->A`] THEN STRIP_TAC THEN
  USE_THEN "pa" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `(p:(K->A)->(K->A)) v IN
    group_carrier(FST(group_coinduced G h (ring_module l) (\y:K x:A. x))) /\
    (p:(K->A)->(K->A)) v' IN
    group_carrier(FST(group_coinduced G h (ring_module l) (\y:K x:A. x)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP GROUP_COINDUCED_RING_OPERATIONS th]) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC(RING_RULE
       `!r x y x' y':A.
          x IN ring_carrier r /\ y IN ring_carrier r /\
          x' IN ring_carrier r /\ y' IN ring_carrier r
          ==> ring_sub r (ring_add r x y) (ring_add r x' y') =
              ring_add r (ring_sub r x x') (ring_sub r y y')`) THEN
  REPEAT CONJ_TAC THEN USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:A`; `v:K->A`] THEN STRIP_TAC THEN
  USE_THEN "ps" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `(p:(K->A)->(K->A)) v IN
    group_carrier(FST(group_coinduced G h (ring_module l) (\y:K x:A. x)))`
  ASSUME_TAC THENL
   [USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP GROUP_COINDUCED_RING_OPERATIONS th]) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
       `!r s x x':A.
          s IN ring_carrier r /\ x IN ring_carrier r /\ x' IN ring_carrier r
          ==> ring_sub r (ring_mul r s x) (ring_mul r s x') =
              ring_mul r s (ring_sub r x x')`) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "cf"))) THEN
  SUBGOAL_THEN `group_coset_pairing G h l (c:K->A) w = ring_0 l` MP_TAC THENL
   [REMOVE_THEN "orth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:K->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(k:K->A) IN
      group_carrier(FST(group_coinduced G h (ring_module l) (\y:K x:A. x)))`
    ASSUME_TAC THENL
     [USE_THEN "nw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "cf" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "wv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "cf" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    SUBGOAL_THEN
     `(w:K->A) a IN ring_carrier l /\
      (p:(K->A)->(K->A)) w a IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A crossed homomorphism that vanishes at x vanishes at all powers of x.    *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_ZPOW_EQ_ID = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B) z x.
        group_module r G M act /\ z IN crossed_homomorphisms G M act /\
        x IN group_carrier G /\ z x = group_id(FST M)
        ==> !n. z(group_zpow G x n) = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `z:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(z:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "zm"))) THEN
  SUBGOAL_THEN
   `!n. (z:K->B)(group_pow G x n) = group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[group_zpow] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y = group_pow G (x:K) (num_of_int(--n))` THEN
  SUBGOAL_THEN
   `(y:K) IN group_carrier G /\
    (z:K->B) y = group_id(FST(M:B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  REMOVE_THEN "zm" (MP_TAC o SPECL [`group_inv G (y:K)`; `y:K`]) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The parabolic homomorphisms of a subgroup gm of SL2(Z) into a module M    *)
(* are the homomorphisms (crossed homomorphisms for the trivial action) that *)
(* vanish on the elements of trace 2 and -2; they form a submodule of the    *)
(* product module, for every subgroup gm and every module M.                 *)
(* ------------------------------------------------------------------------- *)

let PERIOD_PARABOLIC_HOMS_CROSSED = prove
 (`!gm (M:B group#(A->B->B)).
        gm subgroup_of special_linear_group integer_ring
        ==> period_parabolic_homs gm M =
            {f | f IN crossed_homomorphisms
                       (subgroup_generated (special_linear_group integer_ring)
                                           gm) M (\y:int^2^2 x:B. x) /\
                 !s. s IN gm /\ ring_matrix_trace integer_ring s pow 2 = &4
                     ==> f s = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom;
              CROSSED_HOMOMORPHISMS_TRIVIAL; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]);;

let SUBMODULE_PERIOD_PARABOLIC_HOMS_PRODUCT = prove
 (`!r gm (M:B group#(A->B->B)).
        gm subgroup_of special_linear_group integer_ring /\ module r M
        ==> submodule r (product_module gm (\s:int^2^2. M))
                        (period_parabolic_homs gm M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (gm:int^2^2->bool)`;
    `M:B group#(A->B->B)`; `\y:int^2^2 x:B. x`]
   SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               PERIOD_PARABOLIC_HOMS_CROSSED] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET; IN_ELIM_THM;
              product_module; FST; SND; PRODUCT_GROUP] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `x:int^2^2->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`x:int^2^2->B`; `y:int^2^2->B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_LID; GROUP_ID];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:int^2^2->B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
    ASM_SIMP_TAC[PAIR]]);;

let PERIOD_PARABOLIC_HOMS_SUBGROUP_GENERATED = prove
 (`!r gm (M:B group#(A->B->B)).
        gm subgroup_of special_linear_group integer_ring /\ module r M
        ==> group_carrier
             (subgroup_generated (FST(product_module gm (\s:int^2^2. M)))
                                 (period_parabolic_homs gm M)) =
            period_parabolic_homs gm M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_PERIOD_PARABOLIC_HOMS_PRODUCT) THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* For coefficients in a ring the parabolic homomorphisms are closed under   *)
(* the pointwise operations, and the restriction of a parabolic homomorphism *)
(* to a subgroup is parabolic.                                               *)
(* ------------------------------------------------------------------------- *)

let PERIOD_PARABOLIC_HOMS_RING_CLOSED = prove
 (`!gm (l:A ring).
        gm subgroup_of special_linear_group integer_ring
        ==> (!y y'. y IN period_parabolic_homs gm (ring_module l) /\
                    y' IN period_parabolic_homs gm (ring_module l)
                    ==> RESTRICTION gm (\i. ring_add l (y i) (y' i)) IN
                        period_parabolic_homs gm (ring_module l)) /\
            (!a y. a IN ring_carrier l /\
                   y IN period_parabolic_homs gm (ring_module l)
                   ==> RESTRICTION gm (\i. ring_mul l a (y i)) IN
                       period_parabolic_homs gm (ring_module l)) /\
            RESTRICTION gm (\i. ring_0 l) IN
            period_parabolic_homs gm (ring_module l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SUBMODULE_PERIOD_PARABOLIC_HOMS_PRODUCT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; product_module; FST; SND;
              PRODUCT_GROUP; RING_MODULE_COMPONENTS] THEN
  SIMP_TAC[]);;

let PERIOD_PARABOLIC_HOMS_RESTRICTION = prove
 (`!gm gm' (M:B group#(A->B->B)) y.
        gm subgroup_of special_linear_group integer_ring /\
        gm' subgroup_of special_linear_group integer_ring /\
        gm' SUBSET gm /\
        y IN period_parabolic_homs gm M
        ==> RESTRICTION gm' y IN period_parabolic_homs gm' M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; CONJUNCT2 SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `gm:int^2^2->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `gm':int^2^2->bool`] CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RESTRICTION; IN_SUBGROUP_MUL]);;

(* ========================================================================= *)
(* MANIN SYMBOLS AND THE PARABOLIC CLASSES.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Manin symbols of a subgroup gm of SL2(Z) with values in a module M:   *)
(* the coset functions c with c + S c = 0 and c + U c + U U c = 0, where     *)
(* S = sl2_s and U = S T (S S = U U U = -I). For gm containing -I the        *)
(* crossed homomorphism z of SL2(Z) in the coset functions with z(S) =       *)
(* z(U) = c vanishes at -I and at all powers of T = sl2_t; these are all     *)
(* the crossed homomorphisms that vanish at T and at -I.                     *)
(* ------------------------------------------------------------------------- *)

let manin_symbols = new_definition
 `manin_symbols gm (M:B group#(A->B->B)) =
        {c | c IN group_carrier(FST(sl2_coset_module gm M)) /\
             group_mul (FST(sl2_coset_module gm M)) c
               (group_coinduced_action (special_linear_group integer_ring)
                  sl2_s c) =
             group_id(FST(sl2_coset_module gm M)) /\
             group_mul (FST(sl2_coset_module gm M)) c
              (group_mul (FST(sl2_coset_module gm M))
                (group_coinduced_action (special_linear_group integer_ring)
                  (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                  c)
                (group_coinduced_action (special_linear_group integer_ring)
                  (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                  (group_coinduced_action (special_linear_group integer_ring)
                    (group_mul (special_linear_group integer_ring)
                       sl2_s sl2_t)
                    c))) =
             group_id(FST(sl2_coset_module gm M))}`;;

let IN_MANIN_SYMBOLS = prove
 (`!r gm (M:B group#(A->B->B)) c.
        gm subgroup_of special_linear_group integer_ring /\ module r M
        ==> (c IN manin_symbols gm M <=>
             c IN group_carrier(FST(sl2_coset_module gm M)) /\
             (!x. x IN group_carrier(special_linear_group integer_ring)
                  ==> group_mul (FST M) (c x)
                       (c (group_mul (special_linear_group integer_ring)
                             x sl2_s)) =
                      group_id(FST M)) /\
             (!x. x IN group_carrier(special_linear_group integer_ring)
                  ==> group_mul (FST M) (c x)
                       (group_mul (FST M)
                         (c (group_mul (special_linear_group integer_ring) x
                              (group_mul (special_linear_group integer_ring)
                                 sl2_s sl2_t)))
                         (c (group_mul (special_linear_group integer_ring)
                              (group_mul (special_linear_group integer_ring) x
                                (group_mul (special_linear_group integer_ring)
                                   sl2_s sl2_t))
                              (group_mul (special_linear_group integer_ring)
                                 sl2_s sl2_t)))) =
                      group_id(FST M)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[manin_symbols; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(c:int^2^2->B) IN
    group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B))))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; group_coinduced_action] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let manin_symbol_cocycle = new_definition
 `manin_symbol_cocycle gm (M:B group#(A->B->B)) (c:int^2^2->B) =
        sl2_crossed_hom (sl2_coset_module gm M)
         (group_coinduced_action (special_linear_group integer_ring)) c c`;;

let MANIN_SYMBOL_COCYCLE_UNIQUE = prove
 (`!r gm (M:B group#(A->B->B)) c z.
        gm subgroup_of special_linear_group integer_ring /\ module r M /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm M)
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z sl2_s = c /\
        z (group_mul (special_linear_group integer_ring) sl2_s sl2_t) = c
        ==> manin_symbol_cocycle gm M c = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[manin_symbol_cocycle] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`;
    `z:int^2^2->int^2^2->B`] SL2_CROSSED_HOM_UNIQUE) THEN
  ASM_SIMP_TAC[SL2_COSET_MODULE]);;

let MANIN_SYMBOL_COCYCLE = prove
 (`!r gm (M:B group#(A->B->B)) c.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        c IN manin_symbols gm M
        ==> manin_symbol_cocycle gm M c IN
            crossed_homomorphisms (special_linear_group integer_ring)
             (sl2_coset_module gm M)
             (group_coinduced_action (special_linear_group integer_ring)) /\
            manin_symbol_cocycle gm M c sl2_s = c /\
            manin_symbol_cocycle gm M c
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
            c /\
            manin_symbol_cocycle gm M c
             (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
            group_id(FST(sl2_coset_module gm M)) /\
            (!n. manin_symbol_cocycle gm M c
                  (group_zpow (special_linear_group integer_ring) sl2_t n) =
                 group_id(FST(sl2_coset_module gm M)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[manin_symbols; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B))))
        ==> group_coinduced_action (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x`
  (LABEL_TAC "neg") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SL2_COSET_ACTION_NEG THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`;
    `c:int^2^2->B`; `c:int^2^2->B`] SL2_CROSSED_HOM) THEN
  ASM_REWRITE_TAC[GSYM manin_symbol_cocycle] THEN
  ABBREV_TAC `z = manin_symbol_cocycle gm (M:B group#(A->B->B)) c` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "wc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "w0") (K ALL_TAC)))))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`;
    `z:int^2^2->int^2^2->B`] SL2_INTEGER_CROSSED_HOMOMORPHISM_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CROSSED_HOMOMORPHISM_ZPOW_EQ_ID THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`] THEN
  ASM_REWRITE_TAC[SL2_S_T] THEN STRIP_ASSUME_TAC SL2_S_T THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) sl2_t IN
    group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
    group_mul (FST(sl2_coset_module gm M)) c
     (group_coinduced_action (special_linear_group integer_ring) sl2_s
        (z sl2_t)) = c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:int^2^2->int^2^2->B) IN
      crossed_homomorphisms (special_linear_group integer_ring)
       (sl2_coset_module gm (M:B group#(A->B->B)))
       (group_coinduced_action (special_linear_group integer_ring))` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPECL [`sl2_s`; `sl2_t`]))) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) sl2_s
      ((z:int^2^2->int^2^2->B) sl2_t) =
    group_id(FST(sl2_coset_module gm (M:B group#(A->B->B))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`FST(sl2_coset_module gm (M:B group#(A->B->B)))`; `c:int^2^2->B`;
      `group_coinduced_action (special_linear_group integer_ring) sl2_s
        ((z:int^2^2->int^2^2->B) sl2_t)`;
      `group_id(FST(sl2_coset_module gm (M:B group#(A->B->B))))`]
     GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `(z:int^2^2->int^2^2->B) sl2_t`] SL2_COSET_ACTION_S_ST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

let MANIN_SYMBOLS_OF_COCYCLE = prove
 (`!r gm (M:B group#(A->B->B)) z.
        gm subgroup_of special_linear_group integer_ring /\ module r M /\
        z IN crossed_homomorphisms (special_linear_group integer_ring)
              (sl2_coset_module gm M)
              (group_coinduced_action (special_linear_group integer_ring)) /\
        z sl2_t = group_id(FST(sl2_coset_module gm M)) /\
        z (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
        group_id(FST(sl2_coset_module gm M))
        ==> z sl2_s IN manin_symbols gm M /\
            manin_symbol_cocycle gm M (z sl2_s) = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "wc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "w0") (K ALL_TAC)))))))) THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) sl2_s IN
    group_carrier(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
    z (group_mul (special_linear_group integer_ring) sl2_s sl2_t) =
    z sl2_s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:int^2^2->int^2^2->B) IN
      crossed_homomorphisms (special_linear_group integer_ring)
       (sl2_coset_module gm (M:B group#(A->B->B)))
       (group_coinduced_action (special_linear_group integer_ring))` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPECL [`sl2_s`; `sl2_t`]))) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sl2_coset_module gm (M:B group#(A->B->B))`;
    `group_coinduced_action (special_linear_group integer_ring):
     int^2^2->(int^2^2->B)->(int^2^2->B)`;
    `z:int^2^2->int^2^2->B`] SL2_INTEGER_CROSSED_HOMOMORPHISM_NEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[manin_symbols; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MANIN_SYMBOL_COCYCLE_UNIQUE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The map iota from Manin symbols to homomorphisms: iota(c) is the          *)
(* homomorphism x |-> z x 1 of gm (Shapiro) for the cocycle z of c. It is    *)
(* parabolic (Lemma B3): an element of gm of trace 2 or -2 is d T^k d^-1 or  *)
(* its negative (SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR), and         *)
(* z(d T^k d^-1) 1 = z(T^k) d = 0.                                           *)
(* ------------------------------------------------------------------------- *)

let manin_symbol_hom = new_definition
 `manin_symbol_hom gm (M:B group#(A->B->B)) (c:int^2^2->B) =
        RESTRICTION gm
         (\x. manin_symbol_cocycle gm M c x
                (group_id(special_linear_group integer_ring)))`;;

let MANIN_SYMBOL_HOM = prove
 (`!r gm (M:B group#(A->B->B)) c.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        c IN manin_symbols gm M
        ==> manin_symbol_hom gm M c IN
            crossed_homomorphisms
             (subgroup_generated (special_linear_group integer_ring) gm)
             M (\y:int^2^2 x:B. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[manin_symbol_hom] THEN
  MATCH_MP_TAC GROUP_SHAPIRO_CROSSED_HOMOMORPHISM THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module; ETA_AX] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `c:int^2^2->B`] MANIN_SYMBOL_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MANIN_SYMBOL_HOM_PARABOLIC = prove
 (`!r gm (M:B group#(A->B->B)) c.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        c IN manin_symbols gm M
        ==> manin_symbol_hom gm M c IN period_parabolic_homs gm M`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PERIOD_PARABOLIC_HOMS_CROSSED; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOL_HOM THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
  REWRITE_TAC[manin_symbol_hom] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `c:int^2^2->B`] MANIN_SYMBOL_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = manin_symbol_cocycle gm (M:B group#(A->B->B)) c` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN gm
                ==> x IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `s:int^2^2` SL2_EXISTS_EQ_CONJ_T_ZPOW_OF_TRACE_SQ_EQ_FOUR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int^2^2` (X_CHOOSE_THEN `d:int^2^2`
   (X_CHOOSE_THEN `k:int` (CONJUNCTS_THEN2 (LABEL_TAC "e")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s")))))) THEN
  SUBGOAL_THEN
   `group_zpow (special_linear_group integer_ring) sl2_t k IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_ZPOW; SL2_S_T]; ALL_TAC] THEN
  ABBREV_TAC
   `p = group_conjugation (special_linear_group integer_ring) d
          (group_zpow (special_linear_group integer_ring) sl2_t k)` THEN
  SUBGOAL_THEN
   `(p:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring) d
       (group_zpow (special_linear_group integer_ring) sl2_t k))
     (group_inv (special_linear_group integer_ring) d) = p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC];
    ALL_TAC] THEN
  REMOVE_THEN "s" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(p:int^2^2) IN gm
    ==> (z:int^2^2->int^2^2->B) p
          (group_id(special_linear_group integer_ring)) =
        group_id(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "cl") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
      `z:int^2^2->int^2^2->B`; `d:int^2^2`;
      `group_zpow (special_linear_group integer_ring) sl2_t k`]
     GROUP_SHAPIRO_CROSSED_CONJUGATE) THEN
    ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
          SL2_COSET_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  REMOVE_THEN "e" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `s:int^2^2 = p` SUBST_ALL_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    REMOVE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC SL2_INTEGER_NEG_CENTRAL THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `(p:int^2^2) IN gm` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `p = group_mul (special_linear_group integer_ring)
           (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) s`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `M:B group#(A->B->B)`; `z:int^2^2->int^2^2->B`]
   IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "zi")
     (LABEL_TAC "zp"))))) THEN
  REMOVE_THEN "zp" (fun th -> ASM_SIMP_TAC[th; GROUP_ID]) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID] THEN
  REMOVE_THEN "zi" (MP_TAC o SPECL
   [`p:int^2^2`; `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
    `group_id(special_linear_group integer_ring):int^2^2`]) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Lemma B4: every parabolic homomorphism x of gm is iota(c) for a Manin     *)
(* symbol c. A potential of x is a function p on SL2(Z) with p(y a) = x(y) + *)
(* p(a) for y in gm and p(a T) = p(a): on the double coset gm r <T> of the   *)
(* chosen representative r put p(y r T^n) = x(y); this does not depend on y, *)
(* because r T^k r^-1 has trace 2 and x is parabolic. The cocycle            *)
(* a |-> (h |-> p(h a) - p(h)) then vanishes at T and at -I, its value c at  *)
(* S is a Manin symbol, and iota(c) = x.                                     *)
(* ------------------------------------------------------------------------- *)

let SL2_CONJUGATE_T_ZPOW_TRACE = prove
 (`!d m n.
        d IN group_carrier(special_linear_group integer_ring)
        ==> ring_matrix_trace integer_ring
             (group_mul (special_linear_group integer_ring) d
               (group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring)
                   (group_zpow (special_linear_group integer_ring) sl2_t m)
                   (group_inv (special_linear_group integer_ring)
                     (group_zpow (special_linear_group integer_ring)
                        sl2_t n)))
                 (group_inv (special_linear_group integer_ring) d))) pow 2 =
            &4`,
  REWRITE_TAC[SL2_T_ZPOW] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
               RING_MATRIX_TRACE_INTEGER_MAT2;
               INT_ARITH `!n:int. &1 * &1 - n * &0 = &1`] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let SL2_PARABOLIC_POTENTIAL_EXISTS = prove
 (`!r gm (M:B group#(A->B->B)) x.
        gm subgroup_of special_linear_group integer_ring /\ module r M /\
        x IN period_parabolic_homs gm M
        ==> ?p. (!a. a IN group_carrier(special_linear_group integer_ring)
                     ==> p a IN group_carrier(FST M)) /\
                (!y a. y IN gm /\
                       a IN group_carrier(special_linear_group integer_ring)
                       ==> p(group_mul (special_linear_group integer_ring)
                               y a) =
                           group_mul (FST M) (x y) (p a)) /\
                (!a. a IN group_carrier(special_linear_group integer_ring)
                     ==> p(group_mul (special_linear_group integer_ring)
                             a sl2_t) = p a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[PERIOD_PARABOLIC_HOMS_CROSSED; IN_ELIM_THM] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xm")))
   (LABEL_TAC "xp")) THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT2 SL2_S_T) THEN
  MP_TAC SL2_CONJUGATE_T_ZPOW_TRACE THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `sl2_t`] GROUP_ZPOW) THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `sl2_t`] GROUP_ZPOW_NEG) THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `sl2_t`] GROUP_ZPOW_ADD) THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `sl2_t`] GROUP_ZPOW_1) THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `sl2_t`] GROUP_ZPOW_0) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G:(int^2^2)group = special_linear_group integer_ring` THEN
  DISCH_THEN(LABEL_TAC "z0") THEN DISCH_THEN(LABEL_TAC "z1") THEN
  DISCH_THEN(LABEL_TAC "za") THEN DISCH_THEN(LABEL_TAC "zn") THEN
  DISCH_THEN(LABEL_TAC "zc") THEN DISCH_THEN(LABEL_TAC "tr") THEN
  ABBREV_TAC
   `rep = \h:int^2^2. @q:int^2^2.
              ?y n. y IN gm /\
                    q = group_mul G y (group_mul G h (group_zpow G sl2_t n))`
  THEN
  SUBGOAL_THEN
   `!h:int^2^2.
        h IN group_carrier G
        ==> ?y n. y IN gm /\
                  (rep:int^2^2->int^2^2) h =
                  group_mul G y (group_mul G h (group_zpow G sl2_t n))`
  (LABEL_TAC "ra") THENL
   [X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    MAP_EVERY EXISTS_TAC
     [`h:int^2^2`; `group_id G:int^2^2`; `&0:int`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_RID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y h:int^2^2.
        y IN gm /\ h IN group_carrier G
        ==> (rep:int^2^2->int^2^2)(group_mul G y h) = rep h) /\
    (!h. h IN group_carrier G ==> rep(group_mul G h sl2_t) = rep h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")) THENL
   [EXPAND_TAC "rep" THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y':int^2^2` (X_CHOOSE_THEN `n:int`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    SUBGOAL_THEN `(y':int^2^2) IN group_carrier G` ASSUME_TAC THEN
    ASM_SIMP_TAC[] THENL
     [SUBGOAL_THEN `(y:int^2^2) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`group_mul G y' (y:int^2^2)`; `n:int`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN GROUP_TAC;
      SUBGOAL_THEN `(y:int^2^2) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul G y' (group_inv G (y:int^2^2))`; `n:int`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV] THEN GROUP_TAC;
      MAP_EVERY EXISTS_TAC [`y':int^2^2`; `&1 + n:int`] THEN
      ASM_REWRITE_TAC[] THEN GROUP_TAC;
      MAP_EVERY EXISTS_TAC [`y':int^2^2`; `-- &1 + n:int`] THEN
      ASM_REWRITE_TAC[] THEN GROUP_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:int^2^2.
        h IN group_carrier G
        ==> (rep:int^2^2->int^2^2) h IN group_carrier G /\
            ?y n. y IN gm /\
                  h = group_mul G y
                        (group_mul G (rep h) (group_zpow G sl2_t n))`
  (LABEL_TAC "rc") THENL
   [X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "ra" (MP_TAC o SPEC `h:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2` (X_CHOOSE_THEN `n:int`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    SUBGOAL_THEN `(y:int^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`group_inv G (y:int^2^2)`; `--n:int`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV] THEN GROUP_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `pt = \h:int^2^2. (x:int^2^2->B)
            (@y. y IN gm /\
                 ?n. h = group_mul G y
                          (group_mul G ((rep:int^2^2->int^2^2) h)
                                       (group_zpow G sl2_t n)))` THEN
  SUBGOAL_THEN
   `!h y n. h IN group_carrier G /\ y IN gm /\
            h = group_mul G y
                 (group_mul G ((rep:int^2^2->int^2^2) h)
                              (group_zpow G sl2_t n))
            ==> (pt:int^2^2->B) h = x y`
  (LABEL_TAC "pd") THENL
   [MAP_EVERY X_GEN_TAC [`h:int^2^2`; `y:int^2^2`; `n:int`] THEN
    STRIP_TAC THEN EXPAND_TAC "pt" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPEC
     `\y:int^2^2. y IN gm /\
                  ?n. h = group_mul G y
                           (group_mul G ((rep:int^2^2->int^2^2) h)
                                        (group_zpow G sl2_t n))`
     SELECT_AX) THEN
    DISCH_THEN(MP_TAC o SPEC `y:int^2^2`) THEN REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `n:int` THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ABBREV_TAC
     `ys = @y:int^2^2.
              y IN gm /\
              ?n. h = group_mul G y
                       (group_mul G ((rep:int^2^2->int^2^2) h)
                                    (group_zpow G sl2_t n))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:int`)) THEN
    USE_THEN "rc" (MP_TAC o SPEC `h:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ABBREV_TAC `q = (rep:int^2^2->int^2^2) h` THEN
    SUBGOAL_THEN
     `(y:int^2^2) IN group_carrier G /\ (ys:int^2^2) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_trace integer_ring
        (group_mul G (group_inv G ys) (y:int^2^2)) pow 2 = &4`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_inv G ys) (y:int^2^2) =
        group_mul G q
         (group_mul G
           (group_mul G (group_zpow G sl2_t m)
                        (group_inv G (group_zpow G sl2_t n)))
           (group_inv G q))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_mul G (group_inv G ys)
           (group_mul G
             (group_mul G (y:int^2^2)
                (group_mul G q (group_zpow G sl2_t n)))
             (group_inv G (group_mul G q (group_zpow G sl2_t n))))` THEN
        CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul G (y:int^2^2) (group_mul G q (group_zpow G sl2_t n)) =
          group_mul G ys (group_mul G q (group_zpow G sl2_t m))`
        SUBST1_TAC THENL
         [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
          FIRST_ASSUM ACCEPT_TAC;
          GROUP_TAC];
        USE_THEN "tr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:int^2^2->B)(group_mul G (group_inv G ys) y) =
      group_id(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [USE_THEN "xp" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:int^2^2) = group_mul G ys (group_mul G (group_inv G ys) y)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL [GROUP_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; GROUP_MUL_RID];
    ALL_TAC] THEN
  EXISTS_TAC `pt:int^2^2->B` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "rc" (MP_TAC o SPEC `a:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y0:int^2^2`
     (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))) THEN
    USE_THEN "pd" (MP_TAC o SPECL [`a:int^2^2`; `y0:int^2^2`; `n:int`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `a:int^2^2`] THEN STRIP_TAC THEN
    USE_THEN "rc" (MP_TAC o SPEC `a:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y0:int^2^2`
     (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `(y:int^2^2) IN group_carrier G /\ (y0:int^2^2) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "pd" (MP_TAC o SPECL [`a:int^2^2`; `y0:int^2^2`; `n:int`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pd" (MP_TAC o SPECL
     [`group_mul G y (a:int^2^2)`; `group_mul G y (y0:int^2^2)`; `n:int`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; IN_SUBGROUP_MUL] THEN
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      GROUP_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `a:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "rc" (MP_TAC o SPEC `a:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y0:int^2^2`
     (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(y0:int^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "pd" (MP_TAC o SPECL [`a:int^2^2`; `y0:int^2^2`; `n:int`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pd" (MP_TAC o SPECL
     [`group_mul G (a:int^2^2) sl2_t`; `y0:int^2^2`; `n + &1:int`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL] THEN
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
      GROUP_TAC;
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]]);;

let MANIN_SYMBOL_HOM_SURJECTIVE = prove
 (`!r gm (M:B group#(A->B->B)) x.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\ module r M /\
        x IN period_parabolic_homs gm M
        ==> ?c. c IN manin_symbols gm M /\ manin_symbol_hom gm M c = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `x:int^2^2->B`] SL2_PARABOLIC_POTENTIAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->B` (CONJUNCTS_THEN2 (LABEL_TAC "pc")
   (CONJUNCTS_THEN2 (LABEL_TAC "pg") (LABEL_TAC "pt")))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "period_parabolic_homs")) (concl th))) THEN
  ASM_SIMP_TAC[PERIOD_PARABOLIC_HOMS_CROSSED; IN_ELIM_THM] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "xe")
     (CONJUNCTS_THEN2 (LABEL_TAC "xc") (K ALL_TAC)))
   (LABEL_TAC "xp")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  SUBGOAL_THEN
   `!y:int^2^2. y IN gm
                ==> y IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  MP_TAC SL2_INTEGER_NEG_CENTRAL THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nc") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `(x:int^2^2->B) (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
    group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [USE_THEN "xp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_MATRIX_TRACE_INTEGER_MAT2] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC
   `z = RESTRICTION (group_carrier(special_linear_group integer_ring))
         (\a:int^2^2.
            RESTRICTION (group_carrier(special_linear_group integer_ring))
             (\h:int^2^2.
                group_mul (FST(M:B group#(A->B->B)))
                 ((p:int^2^2->B)
                    (group_mul (special_linear_group integer_ring) h a))
                 (group_inv (FST M) (p h))))` THEN
  SUBGOAL_THEN
   `!a h. a IN group_carrier(special_linear_group integer_ring) /\
          h IN group_carrier(special_linear_group integer_ring)
          ==> (z:int^2^2->int^2^2->B) a h =
              group_mul (FST(M:B group#(A->B->B)))
               ((p:int^2^2->B)
                  (group_mul (special_linear_group integer_ring) h a))
               (group_inv (FST M) (p h))`
  (LABEL_TAC "zv") THENL
   [EXPAND_TAC "z" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (sl2_coset_module gm (M:B group#(A->B->B)))
      (group_coinduced_action (special_linear_group integer_ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[sl2_coset_module] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `M:B group#(A->B->B)`; `z:int^2^2->int^2^2->B`]
     IN_CROSSED_HOMOMORPHISMS_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `a:int^2^2` THEN DISCH_TAC THEN EXPAND_TAC "z" THEN
      ASM_REWRITE_TAC[RESTRICTION;
                      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      MAP_EVERY X_GEN_TAC [`a:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MAP_EVERY X_GEN_TAC [`a:int^2^2`; `y:int^2^2`; `h:int^2^2`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC] THEN
      SUBGOAL_THEN
       `(x:int^2^2->B) y IN group_carrier(FST(M:B group#(A->B->B))) /\
        (p:int^2^2->B) h IN group_carrier(FST M) /\
        p (group_mul (special_linear_group integer_ring) h a) IN
        group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ABELIAN_GROUP_WORD_TAC;
      MAP_EVERY X_GEN_TAC [`a:int^2^2`; `b:int^2^2`; `h:int^2^2`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC] THEN
      SUBGOAL_THEN
       `(p:int^2^2->B) h IN group_carrier(FST(M:B group#(A->B->B))) /\
        p (group_mul (special_linear_group integer_ring) h a) IN
        group_carrier(FST M) /\
        p (group_mul (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) h a) b) IN
        group_carrier(FST M)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ABELIAN_GROUP_WORD_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2->int^2^2->B) sl2_t =
    group_id(FST(sl2_coset_module gm (M:B group#(A->B->B)))) /\
    z (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
    group_id(FST(sl2_coset_module gm M))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`]
          SL2_COSET_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    EXPAND_TAC "z" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN CONJ_TAC THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RINV];
      REMOVE_THEN "nc" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RINV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `z:int^2^2->int^2^2->B`] MANIN_SYMBOLS_OF_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `(z:int^2^2->int^2^2->B) sl2_s` THEN
  ASM_REWRITE_TAC[manin_symbol_hom] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `gm:int^2^2->bool` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
  SUBGOAL_THEN
   `(p:int^2^2->B) y =
    group_mul (FST(M:B group#(A->B->B))) (x y)
     (p (group_id(special_linear_group integer_ring)))`
  SUBST1_TAC THENL
   [REMOVE_THEN "pg" (MP_TAC o SPECL
     [`y:int^2^2`; `group_id(special_linear_group integer_ring):int^2^2`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:int^2^2->B) y IN group_carrier(FST(M:B group#(A->B->B))) /\
    (p:int^2^2->B) (group_id(special_linear_group integer_ring)) IN
    group_carrier(FST M)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
  SPEC_TAC(`(p:int^2^2->B) (group_id(special_linear_group integer_ring))`,
           `u:B`) THEN
  SPEC_TAC(`(x:int^2^2->B) y`,`v:B`) THEN
  REPEAT STRIP_TAC THEN GROUP_TAC);;

(* ========================================================================= *)
(* THE PAIRING OF MANIN SYMBOLS WITH HOMOMORPHISMS AND THE FORM ON THE       *)
(* PARABOLIC CLASSES. Coefficients: a commutative ring l; from Lemma B1 on   *)
(* without elements of additive order 2 or 3.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rules of the pairing for the coset functions of a subgroup gm of      *)
(* finite index of SL2(Z), collected: symmetric, bilinear, invariant.        *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_PAIRING_CLAUSES = prove
 (`!gm (l:A ring).
    gm subgroup_of special_linear_group integer_ring /\
    FINITE {left_coset (special_linear_group integer_ring) x gm | x |
            x IN group_carrier(special_linear_group integer_ring)}
    ==> (!c w. c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l c w =
                   group_coset_pairing (special_linear_group integer_ring)
                     gm l w c) /\
        (!c w w'.
               c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w' IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l c
                     (group_mul (FST(sl2_coset_module gm (ring_module l)))
                                w w') =
                   ring_add l
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w)
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w')) /\
        (!c w. c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l c
                     (group_inv (FST(sl2_coset_module gm (ring_module l)))
                                w) =
                   ring_neg l
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w)) /\
        (!c. c IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
             ==> group_coset_pairing (special_linear_group integer_ring)
                   gm l c
                   (group_id (FST(sl2_coset_module gm (ring_module l)))) =
                 ring_0 l) /\
        (!a c w.
               a IN ring_carrier l /\
               c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l c
                     (SND(sl2_coset_module gm (ring_module l)) a w) =
                   ring_mul l a
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w)) /\
        (!a c w.
               a IN group_carrier(special_linear_group integer_ring) /\
               c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l
                     (group_coinduced_action
                        (special_linear_group integer_ring) a c)
                     (group_coinduced_action
                        (special_linear_group integer_ring) a w) =
                   group_coset_pairing (special_linear_group integer_ring)
                     gm l c w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `gm:int^2^2->bool`; `l:A ring`]
        GROUP_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                 `w:int^2^2->A`; `a:int^2^2`]
        GROUP_COSET_PAIRING_ACTION) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module]);;

let SL2_COSET_PAIRING_LCLAUSES = prove
 (`!gm (l:A ring).
    gm subgroup_of special_linear_group integer_ring /\
    FINITE {left_coset (special_linear_group integer_ring) x gm | x |
            x IN group_carrier(special_linear_group integer_ring)}
    ==> (!c c' w.
               c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               c' IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l
                     (group_mul (FST(sl2_coset_module gm (ring_module l)))
                                c c') w =
                   ring_add l
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w)
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c' w)) /\
        (!c w. c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l
                     (group_inv (FST(sl2_coset_module gm (ring_module l)))
                                c) w =
                   ring_neg l
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w)) /\
        (!w. w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
             ==> group_coset_pairing (special_linear_group integer_ring)
                   gm l
                   (group_id (FST(sl2_coset_module gm (ring_module l)))) w =
                 ring_0 l) /\
        (!a c w.
               a IN ring_carrier l /\
               c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
               ==> group_coset_pairing (special_linear_group integer_ring)
                     gm l
                     (SND(sl2_coset_module gm (ring_module l)) a c) w =
                   ring_mul l a
                    (group_coset_pairing (special_linear_group integer_ring)
                       gm l c w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
             CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `FST(sl2_coset_module gm (ring_module (l:A ring)))`;
    `SND(sl2_coset_module gm (ring_module (l:A ring)))`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let psym = CONJUNCT1 th in
    let sym_tac = MATCH_MP_TAC psym THEN
                  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID] in
    REPEAT STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_coset_pairing (special_linear_group integer_ring) gm l w
         (group_mul (FST(sl2_coset_module gm (ring_module (l:A ring))))
                    c c')` THEN
      CONJ_TAC THENL [sym_tac; ALL_TAC] THEN
      ASM_SIMP_TAC[el 1 (CONJUNCTS th)] THEN BINOP_TAC THEN sym_tac;
      TRANS_TAC EQ_TRANS
       `group_coset_pairing (special_linear_group integer_ring) gm l w
         (group_inv (FST(sl2_coset_module gm (ring_module (l:A ring))))
                    c)` THEN
      CONJ_TAC THENL [sym_tac; ALL_TAC] THEN
      ASM_SIMP_TAC[el 2 (CONJUNCTS th)] THEN AP_TERM_TAC THEN sym_tac;
      TRANS_TAC EQ_TRANS
       `group_coset_pairing (special_linear_group integer_ring) gm l w
         (group_id (FST(sl2_coset_module gm (ring_module (l:A ring)))))`
      THEN
      CONJ_TAC THENL [sym_tac; ASM_SIMP_TAC[el 3 (CONJUNCTS th)]];
      TRANS_TAC EQ_TRANS
       `group_coset_pairing (special_linear_group integer_ring) gm l w
         (SND(sl2_coset_module gm (ring_module (l:A ring))) a c)` THEN
      CONJ_TAC THENL [sym_tac; ALL_TAC] THEN
      ASM_SIMP_TAC[el 4 (CONJUNCTS th)] THEN AP_TERM_TAC THEN sym_tac]));;

(* ------------------------------------------------------------------------- *)
(* The same rules one by one.                                                *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_PAIRING_SYM = prove
 (`!gm (l:A ring) c w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c w =
            group_coset_pairing (special_linear_group integer_ring) gm l w c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 0 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let SL2_COSET_PAIRING_RADD = prove
 (`!gm (l:A ring) c w w'.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w' IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c
             (group_mul (FST(sl2_coset_module gm (ring_module l))) w w') =
            ring_add l
             (group_coset_pairing (special_linear_group integer_ring)
                gm l c w)
             (group_coset_pairing (special_linear_group integer_ring)
                gm l c w')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let SL2_COSET_PAIRING_RNEG = prove
 (`!gm (l:A ring) c w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c
             (group_inv (FST(sl2_coset_module gm (ring_module l))) w) =
            ring_neg l
             (group_coset_pairing (special_linear_group integer_ring)
                gm l c w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let SL2_COSET_PAIRING_RID = prove
 (`!gm (l:A ring) c.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c
             (group_id (FST(sl2_coset_module gm (ring_module l)))) =
            ring_0 l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let SL2_COSET_PAIRING_RSMUL = prove
 (`!gm (l:A ring) a c w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        a IN ring_carrier l /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c
             (SND(sl2_coset_module gm (ring_module l)) a w) =
            ring_mul l a
             (group_coset_pairing (special_linear_group integer_ring)
                gm l c w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let SL2_COSET_PAIRING_ACTION = prove
 (`!gm (l:A ring) c w a.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        a IN group_carrier(special_linear_group integer_ring) /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l
             (group_coinduced_action (special_linear_group integer_ring) a c)
             (group_coinduced_action (special_linear_group integer_ring) a w) =
            group_coset_pairing (special_linear_group integer_ring) gm l c w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let SL2_COSET_PAIRING_LADD = prove
 (`!gm (l:A ring) c c' w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        c' IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> group_coset_pairing (special_linear_group integer_ring) gm l
             (group_mul (FST(sl2_coset_module gm (ring_module l))) c c') w =
            ring_add l
             (group_coset_pairing (special_linear_group integer_ring)
                gm l c w)
             (group_coset_pairing (special_linear_group integer_ring)
                gm l c' w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_LCLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o el 0 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let IN_SL2_COSET_RING = prove
 (`!gm (l:A ring) f.
        gm subgroup_of special_linear_group integer_ring
        ==> (f IN group_carrier(FST(sl2_coset_module gm (ring_module l))) <=>
             EXTENSIONAL
              (group_carrier(special_linear_group integer_ring)) f /\
             (!x. x IN group_carrier(special_linear_group integer_ring)
                  ==> f x IN ring_carrier l) /\
             (!y x. y IN gm /\
                    x IN group_carrier(special_linear_group integer_ring)
                    ==> f(group_mul (special_linear_group integer_ring) y x) =
                        f x))`,
  REWRITE_TAC[sl2_coset_module; IN_GROUP_COINDUCED_RING]);;

let SL2_COSET_RING_OPERATIONS = prove
 (`!gm (l:A ring).
        gm subgroup_of special_linear_group integer_ring
        ==> group_id(FST(sl2_coset_module gm (ring_module l))) =
            RESTRICTION (group_carrier(special_linear_group integer_ring))
                        (\x. ring_0 l) /\
            (!f. group_inv(FST(sl2_coset_module gm (ring_module l))) f =
                 RESTRICTION (group_carrier(special_linear_group integer_ring))
                             (\x. ring_neg l (f x))) /\
            (!f f'. group_mul(FST(sl2_coset_module gm (ring_module l))) f f' =
                    RESTRICTION
                     (group_carrier(special_linear_group integer_ring))
                     (\x. ring_add l (f x) (f' x))) /\
            (!a f. SND(sl2_coset_module gm (ring_module l)) a f =
                   RESTRICTION
                    (group_carrier(special_linear_group integer_ring))
                    (\x. ring_mul l a (f x)))`,
  REWRITE_TAC[sl2_coset_module; GROUP_COINDUCED_RING_OPERATIONS]);;

(* ------------------------------------------------------------------------- *)
(* Lemma B1: a Manin symbol is orthogonal to W^S + W^U, so that <c, w>       *)
(* depends only on the homomorphism u_w = sl2_coset_hom gm (ring_module l) w *)
(* (whose kernel is W^S + W^U by SL2_COSET_HOM_EQ_ID).                       *)
(* ------------------------------------------------------------------------- *)

let MANIN_SYMBOLS_ORTHOGONAL = prove
 (`!gm (l:A ring) c w1 w2.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        c IN manin_symbols gm (ring_module l) /\
        w1 IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w2 IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        group_coinduced_action (special_linear_group integer_ring)
          sl2_s w1 = w1 /\
        group_coinduced_action (special_linear_group integer_ring)
          (group_mul (special_linear_group integer_ring) sl2_s sl2_t) w2 = w2
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c
             (group_mul (FST(sl2_coset_module gm (ring_module l))) w1 w2) =
            ring_0 l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[manin_symbols; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (K ALL_TAC))) THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_LCLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun lth -> DISCH_THEN(fun rth ->
   DISCH_THEN(fun t3 -> DISCH_THEN(fun t2 ->
    let ladd = el 0 (CONJUNCTS lth) and lid = el 2 (CONJUNCTS lth)
    and radd = el 1 (CONJUNCTS rth) and pact = el 5 (CONJUNCTS rth) in
    SUBGOAL_THEN
     `group_coset_pairing (special_linear_group integer_ring) gm l
        (c:int^2^2->A) w1 = ring_0 l`
    ASSUME_TAC THENL
     [MATCH_MP_TAC t2 THEN REWRITE_TAC[GROUP_COSET_PAIRING] THEN
      MP_TAC(ISPECL
       [`c:int^2^2->A`;
        `group_coinduced_action (special_linear_group integer_ring)
           sl2_s (c:int^2^2->A)`;
        `w1:int^2^2->A`] ladd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_coset_pairing (special_linear_group integer_ring) gm l
         (group_id(FST(sl2_coset_module gm (ring_module (l:A ring))))) w1 =
        ring_0 l /\
        group_coset_pairing (special_linear_group integer_ring) gm l
         (group_coinduced_action (special_linear_group integer_ring)
            sl2_s (c:int^2^2->A)) w1 =
        group_coset_pairing (special_linear_group integer_ring) gm l c w1`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC lid THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`sl2_s`; `c:int^2^2->A`; `w1:int^2^2->A`] pact) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coset_pairing (special_linear_group integer_ring) gm l
        (c:int^2^2->A) w2 = ring_0 l`
    ASSUME_TAC THENL
     [MATCH_MP_TAC t3 THEN REWRITE_TAC[GROUP_COSET_PAIRING] THEN
      SUBGOAL_THEN
       `group_coset_pairing (special_linear_group integer_ring) gm l
         (group_coinduced_action (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
            (c:int^2^2->A)) w2 =
        group_coset_pairing (special_linear_group integer_ring) gm l c w2`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`group_mul (special_linear_group integer_ring) sl2_s sl2_t`;
          `c:int^2^2->A`; `w2:int^2^2->A`] pact) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_coset_pairing (special_linear_group integer_ring) gm l
         (group_coinduced_action (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
            (group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
              (c:int^2^2->A))) w2 =
        group_coset_pairing (special_linear_group integer_ring) gm l c w2`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`group_mul (special_linear_group integer_ring) sl2_s sl2_t`;
          `group_coinduced_action (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
            (c:int^2^2->A)`; `w2:int^2^2->A`] pact) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`c:int^2^2->A`;
        `group_mul (FST(sl2_coset_module gm (ring_module (l:A ring))))
          (group_coinduced_action (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
            (c:int^2^2->A))
          (group_coinduced_action (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
            (group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
              c))`;
        `w2:int^2^2->A`] ladd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`group_coinduced_action (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
           (c:int^2^2->A)`;
        `group_coinduced_action (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
           (group_coinduced_action (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
             (c:int^2^2->A))`;
        `w2:int^2^2->A`] ladd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_coset_pairing (special_linear_group integer_ring) gm l
         (group_id(FST(sl2_coset_module gm (ring_module (l:A ring))))) w2 =
        ring_0 l`
      SUBST1_TAC THENL
       [MATCH_MP_TAC lid THEN ASM_REWRITE_TAC[];
        DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:int^2^2->A`; `w1:int^2^2->A`; `w2:int^2^2->A`]
          radd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0])))));;

let MANIN_SYMBOLS_PAIRING_HOM = prove
 (`!gm (l:A ring) c w w'.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        c IN manin_symbols gm (ring_module l) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w' IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        sl2_coset_hom gm (ring_module l) w =
        sl2_coset_hom gm (ring_module l) w'
        ==> group_coset_pairing (special_linear_group integer_ring) gm l c w =
            group_coset_pairing (special_linear_group integer_ring) gm l c w'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "t2")
     (CONJUNCTS_THEN2 (LABEL_TAC "t3") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`]
        MANIN_SYMBOLS_ORTHOGONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "b1") THEN
  REMOVE_THEN "t2" (K ALL_TAC) THEN REMOVE_THEN "t3" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(c:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(c:int^2^2->A) IN manin_symbols gm (ring_module l)` THEN
    SIMP_TAC[manin_symbols; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_HOM_LINEAR) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `d = group_div (FST(sl2_coset_module gm (ring_module (l:A ring)))) w w'`
  THEN
  SUBGOAL_THEN
   `(d:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sl2_coset_hom gm (ring_module l) d =
    RESTRICTION gm (\x:int^2^2. group_id(FST(ring_module (l:A ring))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_DIV_REFL o lhand o snd) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
                 `d:int^2^2->A`] SL2_COSET_HOM_EQ_ID) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:int^2^2->A` (X_CHOOSE_THEN `w2:int^2^2->A`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "b1" (MP_TAC o SPECL [`w1:int^2^2->A`; `w2:int^2^2->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
  EXPAND_TAC "d" THEN REWRITE_TAC[group_div] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        SL2_COSET_PAIRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[el 1 (CONJUNCTS th); el 2 (CONJUNCTS th); GROUP_INV]) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r /\
              ring_add r a (ring_neg r b) = ring_0 r
              ==> a = b`) THEN
  EXISTS_TAC `l:A ring` THEN ASM_REWRITE_TAC[GROUP_COSET_PAIRING]);;

(* ------------------------------------------------------------------------- *)
(* Lemma B2 (b): the Manin symbols are exactly the coset functions           *)
(* orthogonal to W^S + W^U (no hypothesis on torsion): if c is orthogonal    *)
(* to it then c + S c is orthogonal to every w (to w + S w, which is         *)
(* S-invariant), hence zero; likewise c + U c + U U c.                       *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_PAIRING_NONDEGENERATE = prove
 (`!gm (l:A ring) c.
        gm subgroup_of special_linear_group integer_ring /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        (!w. w IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
             ==> group_coset_pairing (special_linear_group integer_ring)
                   gm l c w = ring_0 l)
        ==> c = group_id(FST(sl2_coset_module gm (ring_module l)))`,
  REWRITE_TAC[sl2_coset_module; GROUP_COSET_PAIRING_NONDEGENERATE]);;

let SL2_COSET_PAIRING_RIESZ = prove
 (`!gm (l:A ring) f.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        module_homomorphism l
         (sl2_coset_module gm (ring_module l),ring_module l) f
        ==> ?c. c IN group_carrier(FST(sl2_coset_module gm
                                         (ring_module l))) /\
                !w. w IN group_carrier(FST(sl2_coset_module gm
                                             (ring_module l)))
                    ==> f w = group_coset_pairing
                               (special_linear_group integer_ring) gm l c w`,
  REWRITE_TAC[sl2_coset_module; GROUP_COSET_PAIRING_RIESZ]);;

let MANIN_SYMBOLS_EQ_ORTHOGONAL = prove
 (`!gm (l:A ring) c.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        (!w1 w2.
            w1 IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
            w2 IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
            group_coinduced_action (special_linear_group integer_ring)
              sl2_s w1 = w1 /\
            group_coinduced_action (special_linear_group integer_ring)
              (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
              w2 = w2
            ==> group_coset_pairing (special_linear_group integer_ring) gm l c
                 (group_mul (FST(sl2_coset_module gm (ring_module l)))
                            w1 w2) =
                ring_0 l)
        ==> c IN manin_symbols gm (ring_module l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "orth"))))) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wc")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "wa") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "w0") (K ALL_TAC)))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(GEN `f:int^2^2->A` (ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `f:int^2^2->A`] SL2_COSET_ACTION_S_ST)) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  ABBREV_TAC `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t`
  THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) sl2_s
      (c:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
    group_coinduced_action (special_linear_group integer_ring) u
      (c:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) u
     (group_coinduced_action (special_linear_group integer_ring) u
       (c:int^2^2->A)) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[manin_symbols; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SL2_COSET_PAIRING_NONDEGENERATE THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `w:int^2^2->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) sl2_s
      (w:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
    group_coinduced_action (special_linear_group integer_ring) u
      (w:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  STRIP_ASSUME_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) u
     (group_coinduced_action (special_linear_group integer_ring) u
       (w:int^2^2->A)) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THEN ASM_SIMP_TAC[] THENL
   [ASM_SIMP_TAC[SL2_COSET_PAIRING_LADD] THEN
  SUBGOAL_THEN
   `group_coset_pairing (special_linear_group integer_ring) gm l
     (group_coinduced_action (special_linear_group integer_ring)
        sl2_s (c:int^2^2->A)) w =
    group_coset_pairing (special_linear_group integer_ring) gm l c
     (group_coinduced_action (special_linear_group integer_ring)
        sl2_s w)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`gm:int^2^2->bool`; `l:A ring`;
      `group_coinduced_action (special_linear_group integer_ring)
         sl2_s (c:int^2^2->A)`;
      `w:int^2^2->A`;
      `sl2_s`] SL2_COSET_PAIRING_ACTION) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SL2_COSET_PAIRING_RADD] THEN
  REMOVE_THEN "orth" (MP_TAC o SPECL
   [`group_mul (FST(sl2_coset_module gm (ring_module (l:A ring)))) w
      (group_coinduced_action (special_linear_group integer_ring)
         sl2_s (w:int^2^2->A))`;
    `group_id(FST(sl2_coset_module gm (ring_module (l:A ring))))`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ID; GROUP_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  ASM_SIMP_TAC[];
    ASM_SIMP_TAC[SL2_COSET_PAIRING_LADD; GROUP_MUL] THEN
  SUBGOAL_THEN
   `group_coset_pairing (special_linear_group integer_ring) gm l
     (group_coinduced_action (special_linear_group integer_ring) u
       (group_coinduced_action (special_linear_group integer_ring) u
         (c:int^2^2->A))) w =
    group_coset_pairing (special_linear_group integer_ring) gm l c
     (group_coinduced_action (special_linear_group integer_ring) u w) /\
    group_coset_pairing (special_linear_group integer_ring) gm l
     (group_coinduced_action (special_linear_group integer_ring) u
         (c:int^2^2->A)) w =
    group_coset_pairing (special_linear_group integer_ring) gm l c
     (group_coinduced_action (special_linear_group integer_ring) u
       (group_coinduced_action (special_linear_group integer_ring) u w))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL
     [`gm:int^2^2->bool`; `l:A ring`;
      `group_coinduced_action (special_linear_group integer_ring) u
        (group_coinduced_action (special_linear_group integer_ring) u
          (c:int^2^2->A))`;
      `group_coinduced_action (special_linear_group integer_ring) u
        (w:int^2^2->A)`;
      `u:int^2^2`] SL2_COSET_PAIRING_ACTION) THEN
    MP_TAC(ISPECL
     [`gm:int^2^2->bool`; `l:A ring`;
      `group_coinduced_action (special_linear_group integer_ring) u
          (c:int^2^2->A)`;
      `w:int^2^2->A`;
      `u:int^2^2`] SL2_COSET_PAIRING_ACTION) THEN
    MP_TAC(ISPECL
     [`gm:int^2^2->bool`; `l:A ring`;
      `group_coinduced_action (special_linear_group integer_ring) u
        (group_coinduced_action (special_linear_group integer_ring) u
          (c:int^2^2->A))`;
      `w:int^2^2->A`;
      `u:int^2^2`] SL2_COSET_PAIRING_ACTION) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SL2_COSET_PAIRING_RADD; GROUP_MUL] THEN
  REMOVE_THEN "orth" (MP_TAC o SPECL
   [`group_id(FST(sl2_coset_module gm (ring_module (l:A ring))))`;
    `group_mul (FST(sl2_coset_module gm (ring_module (l:A ring)))) w
      (group_mul (FST(sl2_coset_module gm (ring_module (l:A ring))))
        (group_coinduced_action (special_linear_group integer_ring) u
          (group_coinduced_action (special_linear_group integer_ring) u
            (w:int^2^2->A)))
        (group_coinduced_action (special_linear_group integer_ring) u w))`])
  THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ID; GROUP_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN ABELIAN_GROUP_WORD_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma B5. For a Manin symbol c, six times iota(c) is the homomorphism     *)
(* u_w of the coset function w = -(c + 2 U c): the cocycle 6 z (z the        *)
(* cocycle of c) has the values 6 c at S and at U, and 6 c = S v - v =       *)
(* (U w - w) + (U v - v) for v = -3 c. Hence 6 <c, iota c'> = -(<c, c'> +    *)
(* 2 <c, U c'>), and the pairing of Manin symbols with the images of Manin   *)
(* symbols is antisymmetric.                                                 *)
(* ------------------------------------------------------------------------- *)

let MANIN_SYMBOL_HOM_SIX = prove
 (`!gm (l:A ring) c.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        c IN manin_symbols gm (ring_module l)
        ==> sl2_coset_hom gm (ring_module l)
             (group_inv (FST(sl2_coset_module gm (ring_module l)))
               (group_mul (FST(sl2_coset_module gm (ring_module l))) c
                 (SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
                   (group_coinduced_action (special_linear_group integer_ring)
                     (group_mul (special_linear_group integer_ring)
                        sl2_s sl2_t) c)))) =
            RESTRICTION gm
             (\x. ring_mul l (ring_of_num l 6)
                    (manin_symbol_hom gm (ring_module l) c x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `FST(sl2_coset_module gm (ring_module (l:A ring)))`;
    `SND(sl2_coset_module gm (ring_module (l:A ring)))`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "ws") THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
                 `c:int^2^2->A`] IN_MANIN_SYMBOLS) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_COMPONENTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cs") (LABEL_TAC "cu"))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`]
        IN_SL2_COSET_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "cv") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
                 `c:int^2^2->A`] MANIN_SYMBOL_COCYCLE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  REWRITE_TAC[manin_symbol_hom] THEN
  ABBREV_TAC `z = manin_symbol_cocycle gm (ring_module (l:A ring)) c` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  ABBREV_TAC `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t`
  THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) u
      (c:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
     (group_coinduced_action (special_linear_group integer_ring) u
        (c:int^2^2->A)) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (FST(sl2_coset_module gm (ring_module (l:A ring))))
     (group_mul (FST(sl2_coset_module gm (ring_module l))) c
       (SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
         (group_coinduced_action (special_linear_group integer_ring)
            u c))) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
    SND(sl2_coset_module gm (ring_module (l:A ring)))
     (ring_neg l (ring_of_num l 3)) (c:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; RING_OF_NUM; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(special_linear_group integer_ring))
     (\a. SND(sl2_coset_module gm (ring_module (l:A ring)))
            (ring_of_num l 6) ((z:int^2^2->int^2^2->A) a)) IN
    crossed_homomorphisms (special_linear_group integer_ring)
      (sl2_coset_module gm (ring_module l))
      (group_coinduced_action (special_linear_group integer_ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `sl2_coset_module gm (ring_module (l:A ring))`;
      `group_coinduced_action (special_linear_group integer_ring):
       int^2^2->(int^2^2->A)->(int^2^2->A)`]
     CROSSED_HOMOMORPHISMS_POINTWISE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
    `group_inv (FST(sl2_coset_module gm (ring_module (l:A ring))))
      (group_mul (FST(sl2_coset_module gm (ring_module l))) c
        (SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
          (group_coinduced_action (special_linear_group integer_ring)
             u c)))`;
    `SND(sl2_coset_module gm (ring_module (l:A ring)))
      (ring_neg l (ring_of_num l 3)) (c:int^2^2->A)`;
    `RESTRICTION (group_carrier(special_linear_group integer_ring))
      (\a. SND(sl2_coset_module gm (ring_module (l:A ring)))
             (ring_of_num l 6) ((z:int^2^2->int^2^2->A) a))`]
   SL2_COSET_HOM_OF_COCYCLE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SL2_COSET_RING_OPERATIONS; group_coinduced_action] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN CONJ_TAC THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THENL
     [MATCH_MP_TAC(RING_RULE
   `!r a b:A.
       a IN ring_carrier r /\ b IN ring_carrier r /\
       ring_add r a b = ring_0 r
       ==> ring_mul r (ring_of_num r 6) a =
           ring_add r (ring_mul r (ring_neg r (ring_of_num r 3)) b)
            (ring_neg r (ring_mul r (ring_neg r (ring_of_num r 3)) a))`) THEN
  ASM_SIMP_TAC[GROUP_MUL];
      MATCH_MP_TAC(RING_RULE
   `!r a b d:A.
       a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
       ring_add r a (ring_add r b d) = ring_0 r
       ==> ring_mul r (ring_of_num r 6) a =
           ring_add r
            (ring_add r
              (ring_neg r (ring_add r b (ring_mul r (ring_of_num r 2) d)))
              (ring_neg r
               (ring_neg r (ring_add r a (ring_mul r (ring_of_num r 2) b)))))
            (ring_add r (ring_mul r (ring_neg r (ring_of_num r 3)) b)
              (ring_neg r (ring_mul r (ring_neg r (ring_of_num r 3)) a)))`)
  THEN ASM_SIMP_TAC[GROUP_MUL]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:int^2^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; SL2_COSET_RING_OPERATIONS; GROUP_ID]]);;

let MANIN_SYMBOLS_PAIRING_SIX = prove
 (`!gm (l:A ring) c c' w'.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        c IN manin_symbols gm (ring_module l) /\
        c' IN manin_symbols gm (ring_module l) /\
        w' IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        sl2_coset_hom gm (ring_module l) w' =
        manin_symbol_hom gm (ring_module l) c'
        ==> ring_mul l (ring_of_num l 6)
             (group_coset_pairing (special_linear_group integer_ring) gm l
                c w') =
            ring_neg l
             (ring_add l
               (group_coset_pairing (special_linear_group integer_ring) gm l
                  c c')
               (ring_mul l (ring_of_num l 2)
                 (group_coset_pairing (special_linear_group integer_ring) gm l
                    c
                    (group_coinduced_action
                      (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring)
                         sl2_s sl2_t) c'))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "t2")
     (CONJUNCTS_THEN2 (LABEL_TAC "t3") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ph") THEN
  REMOVE_THEN "t2" (K ALL_TAC) THEN REMOVE_THEN "t3" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(c:int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
    (c':int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(c:int^2^2->A) IN manin_symbols gm (ring_module l)`;
      `(c':int^2^2->A) IN manin_symbols gm (ring_module l)`] THEN
    SIMP_TAC[manin_symbols; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`l:A ring`; `FST(sl2_coset_module gm (ring_module (l:A ring)))`;
    `SND(sl2_coset_module gm (ring_module (l:A ring)))`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "ws") THEN
  MP_TAC SL2_S_ST_PRODUCTS THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c':int^2^2->A`]
        MANIN_SYMBOL_HOM_SIX) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_HOM_LINEAR) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_of_num (l:A ring) 6`; `w':int^2^2->A`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; product_module; SND;
                  RING_MODULE_COMPONENTS] THEN
  ABBREV_TAC `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t`
  THEN
  SUBGOAL_THEN
   `group_coinduced_action (special_linear_group integer_ring) u
      (c':int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
     (group_coinduced_action (special_linear_group integer_ring) u
        (c':int^2^2->A)) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
    SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 6)
     (w':int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (FST(sl2_coset_module gm (ring_module (l:A ring))))
     (group_mul (FST(sl2_coset_module gm (ring_module l))) c'
       (SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
         (group_coinduced_action (special_linear_group integer_ring)
            u c'))) IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_coset_pairing (special_linear_group integer_ring) gm l c
     (SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 6)
        (w':int^2^2->A))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SL2_COSET_PAIRING_RSMUL THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_coset_pairing (special_linear_group integer_ring) gm l c
     (group_inv (FST(sl2_coset_module gm (ring_module (l:A ring))))
       (group_mul (FST(sl2_coset_module gm (ring_module l))) c'
         (SND(sl2_coset_module gm (ring_module l)) (ring_of_num l 2)
           (group_coinduced_action (special_linear_group integer_ring)
              u c'))))` THEN
  CONJ_TAC THENL
   [REMOVE_THEN "ph" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SL2_COSET_PAIRING_RNEG; SL2_COSET_PAIRING_RADD;
                 SL2_COSET_PAIRING_RSMUL; GROUP_MUL; RING_OF_NUM]]);;

let MANIN_SYMBOLS_PAIRING_ANTISYM = prove
 (`!gm (l:A ring) c c' w w'.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        c IN manin_symbols gm (ring_module l) /\
        c' IN manin_symbols gm (ring_module l) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        w' IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        sl2_coset_hom gm (ring_module l) w =
        manin_symbol_hom gm (ring_module l) c /\
        sl2_coset_hom gm (ring_module l) w' =
        manin_symbol_hom gm (ring_module l) c'
        ==> group_coset_pairing (special_linear_group integer_ring) gm l
              c w' =
            ring_neg l
             (group_coset_pairing (special_linear_group integer_ring) gm l
                c' w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "t2")
     (CONJUNCTS_THEN2 (LABEL_TAC "t3") STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                 `c':int^2^2->A`; `w':int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_SIX) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c':int^2^2->A`;
                 `c:int^2^2->A`; `w:int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_SIX) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "t2" MP_TAC THEN REMOVE_THEN "t3" MP_TAC THEN
  DISCH_THEN(fun t3 -> DISCH_THEN(fun t2 ->
    SUBGOAL_THEN
     `(c:int^2^2->A) IN
      group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
      (c':int^2^2->A) IN
      group_carrier(FST(sl2_coset_module gm (ring_module l)))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(c:int^2^2->A) IN manin_symbols gm (ring_module l)`;
        `(c':int^2^2->A) IN manin_symbols gm (ring_module l)`] THEN
      SIMP_TAC[manin_symbols; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
          SL2_COSET_MODULE) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "wc") (K ALL_TAC))) THEN
    MP_TAC SL2_S_ST_PRODUCTS THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
                   `c':int^2^2->A`] SL2_COSET_ACTION_S_ST) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_mul (FST(sl2_coset_module gm (ring_module (l:A ring)))) c'
       (group_mul (FST(sl2_coset_module gm (ring_module l)))
         (group_coinduced_action (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) sl2_s sl2_t) c')
         (group_coinduced_action (special_linear_group integer_ring)
           (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
           (group_coinduced_action (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
             c'))) =
      group_id(FST(sl2_coset_module gm (ring_module l)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(c':int^2^2->A) IN manin_symbols gm (ring_module l)` THEN
      SIMP_TAC[manin_symbols; IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t` THEN
    SUBGOAL_THEN
     `group_coinduced_action (special_linear_group integer_ring) u
        (c':int^2^2->A) IN
      group_carrier(FST(sl2_coset_module gm (ring_module l)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coinduced_action (special_linear_group integer_ring) u
       (group_coinduced_action (special_linear_group integer_ring) u
        (c':int^2^2->A)) IN
      group_carrier(FST(sl2_coset_module gm (ring_module l)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coset_pairing (special_linear_group integer_ring) gm l c'
       (group_coinduced_action (special_linear_group integer_ring) u
         (c:int^2^2->A)) =
      group_coset_pairing (special_linear_group integer_ring) gm l c
       (group_coinduced_action (special_linear_group integer_ring) u
         (group_coinduced_action (special_linear_group integer_ring) u
           (c':int^2^2->A)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`gm:int^2^2->bool`; `l:A ring`;
        `group_coinduced_action (special_linear_group integer_ring) u
          (group_coinduced_action (special_linear_group integer_ring) u
            (c':int^2^2->A))`;
        `c:int^2^2->A`;
        `u:int^2^2`] SL2_COSET_PAIRING_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SL2_COSET_PAIRING_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coset_pairing (special_linear_group integer_ring) gm l
        (c':int^2^2->A) c =
      group_coset_pairing (special_linear_group integer_ring) gm l c c'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SL2_COSET_PAIRING_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l
       (group_coset_pairing (special_linear_group integer_ring) gm l
          (c:int^2^2->A) c')
       (ring_add l
         (group_coset_pairing (special_linear_group integer_ring) gm l c
           (group_coinduced_action (special_linear_group integer_ring) u c'))
         (group_coset_pairing (special_linear_group integer_ring) gm l c
           (group_coinduced_action (special_linear_group integer_ring) u
             (group_coinduced_action (special_linear_group integer_ring) u
                c')))) =
      ring_0 l`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM SL2_COSET_PAIRING_RADD; GROUP_MUL;
                   SL2_COSET_PAIRING_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_add l
       (group_coset_pairing (special_linear_group integer_ring) gm l
          (c:int^2^2->A) w')
       (group_coset_pairing (special_linear_group integer_ring) gm l c' w) =
      ring_0 l`
    MP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(RING_RULE
       `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> ring_add r a b = ring_0 r ==> a = ring_neg r b`) THEN
      REWRITE_TAC[GROUP_COSET_PAIRING]] THEN
    MATCH_MP_TAC t3 THEN
    SIMP_TAC[RING_ADD; GROUP_COSET_PAIRING] THEN
    MATCH_MP_TAC t2 THEN
    SIMP_TAC[RING_ADD; GROUP_COSET_PAIRING] THEN
    MATCH_MP_TAC(RING_RULE
     `!r p q a b d:A.
         p IN ring_carrier r /\ q IN ring_carrier r /\
         a IN ring_carrier r /\ b IN ring_carrier r /\
         d IN ring_carrier r /\
         ring_mul r (ring_of_num r 6) p =
         ring_neg r (ring_add r a (ring_mul r (ring_of_num r 2) b)) /\
         ring_mul r (ring_of_num r 6) q =
         ring_neg r (ring_add r a (ring_mul r (ring_of_num r 2) d)) /\
         ring_add r a (ring_add r b d) = ring_0 r
         ==> ring_add r
              (ring_add r (ring_add r p q)
                (ring_add r (ring_add r p q) (ring_add r p q)))
              (ring_add r (ring_add r p q)
                (ring_add r (ring_add r p q) (ring_add r p q))) =
             ring_0 r`) THEN
    MAP_EVERY EXISTS_TAC
     [`group_coset_pairing (special_linear_group integer_ring) gm l
         (c:int^2^2->A) c'`;
      `group_coset_pairing (special_linear_group integer_ring) gm l
         (c:int^2^2->A)
         (group_coinduced_action (special_linear_group integer_ring) u c')`;
      `group_coset_pairing (special_linear_group integer_ring) gm l
         (c:int^2^2->A)
         (group_coinduced_action (special_linear_group integer_ring) u
           (group_coinduced_action (special_linear_group integer_ring) u
              c'))`] THEN
    ASM_REWRITE_TAC[GROUP_COSET_PAIRING])));;

(* ------------------------------------------------------------------------- *)
(* The form on the parabolic classes (Theorem A): for parabolic x, y the     *)
(* value manin_form l gm x y is <c, w> for a Manin symbol c with iota(c) =   *)
(* x and a coset function w with u_w = y. By B1 it does not depend on w, by  *)
(* B5 it does not depend on c: this is the formula (A5).                     *)
(* ------------------------------------------------------------------------- *)

let manin_form = new_definition
 `manin_form (l:A ring) gm (x:int^2^2->A) (y:int^2^2->A) =
        group_coset_pairing (special_linear_group integer_ring) gm l
         (@c. c IN manin_symbols gm (ring_module l) /\
              manin_symbol_hom gm (ring_module l) c = x)
         (@w. w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
              sl2_coset_hom gm (ring_module l) w = y)`;;

let PERIOD_PARABOLIC_HOMS_REPRESENT = prove
 (`!gm (l:A ring) x.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x IN period_parabolic_homs gm (ring_module l)
        ==> (?c. c IN manin_symbols gm (ring_module l) /\
                 manin_symbol_hom gm (ring_module l) c = x) /\
            (?w. w IN group_carrier(FST(sl2_coset_module gm
                                         (ring_module l))) /\
                 sl2_coset_hom gm (ring_module l) w = x)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOL_HOM_SURJECTIVE THEN EXISTS_TAC `l:A ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    MATCH_MP_TAC SL2_COSET_HOM_SURJECTIVE THEN EXISTS_TAC `l:A ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_COMPONENTS] THEN
    UNDISCH_TAC
     `(x:int^2^2->A) IN period_parabolic_homs gm (ring_module l)` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP PERIOD_PARABOLIC_HOMS_CROSSED th; IN_ELIM_THM]) THEN
    SIMP_TAC[]]);;

let MANIN_SYMBOLS_PAIRING_EQ = prove
 (`!gm (l:A ring) c c' w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        c IN manin_symbols gm (ring_module l) /\
        c' IN manin_symbols gm (ring_module l) /\
        manin_symbol_hom gm (ring_module l) c =
        manin_symbol_hom gm (ring_module l) c' /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        sl2_coset_hom gm (ring_module l) w IN
        period_parabolic_homs gm (ring_module l)
        ==> group_coset_pairing (special_linear_group integer_ring) gm l
              c w =
            group_coset_pairing (special_linear_group integer_ring) gm l
              c' w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`;
                 `sl2_coset_hom gm (ring_module (l:A ring)) w`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int^2^2->A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`;
                 `manin_symbol_hom gm (ring_module (l:A ring)) c'`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MANIN_SYMBOL_HOM_PARABOLIC THEN
    EXISTS_TAC `l:A ring` THEN ASM_REWRITE_TAC[MODULE_RING_MODULE];
    DISCH_THEN(X_CHOOSE_THEN `w1:int^2^2->A` STRIP_ASSUME_TAC o
      CONJUNCT2)] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                 `c1:int^2^2->A`; `w1:int^2^2->A`; `w:int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_ANTISYM) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c':int^2^2->A`;
                 `c1:int^2^2->A`; `w1:int^2^2->A`; `w:int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_ANTISYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let MANIN_FORM = prove
 (`!gm (l:A ring) c w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        c IN manin_symbols gm (ring_module l) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        sl2_coset_hom gm (ring_module l) w IN
        period_parabolic_homs gm (ring_module l)
        ==> manin_form l gm (manin_symbol_hom gm (ring_module l) c)
                            (sl2_coset_hom gm (ring_module l) w) =
            group_coset_pairing (special_linear_group integer_ring) gm l c w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[manin_form] THEN
  MP_TAC(ISPEC
   `\c'. c' IN manin_symbols gm (ring_module (l:A ring)) /\
         manin_symbol_hom gm (ring_module l) c' =
         manin_symbol_hom gm (ring_module l) c` SELECT_AX) THEN
  DISCH_THEN(MP_TAC o SPEC `c:int^2^2->A`) THEN
  MP_TAC(ISPEC
   `\w'. w' IN group_carrier(FST(sl2_coset_module gm
                                  (ring_module (l:A ring)))) /\
         sl2_coset_hom gm (ring_module l) w' =
         sl2_coset_hom gm (ring_module l) w` SELECT_AX) THEN
  DISCH_THEN(MP_TAC o SPEC `w:int^2^2->A`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w0 = @w'. w' IN group_carrier(FST(sl2_coset_module gm
                                       (ring_module (l:A ring)))) /\
              sl2_coset_hom gm (ring_module l) w' =
              sl2_coset_hom gm (ring_module l) w` THEN
  ABBREV_TAC
   `c0 = @c'. c' IN manin_symbols gm (ring_module (l:A ring)) /\
              manin_symbol_hom gm (ring_module l) c' =
              manin_symbol_hom gm (ring_module l) c` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_coset_pairing (special_linear_group integer_ring) gm l
      (c0:int^2^2->A) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOLS_PAIRING_HOM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MANIN_SYMBOLS_PAIRING_EQ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The form is antisymmetric (B5) and bilinear; on Manin symbols:            *)
(* 6 b(iota c, iota c') = -(<c, c'> + 2 <c, U c'>).                          *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_HOM_CLAUSES = prove
 (`!gm (l:A ring).
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm
        ==> (!w w'. w IN group_carrier(FST(sl2_coset_module gm
                                            (ring_module l))) /\
                    w' IN group_carrier(FST(sl2_coset_module gm
                                             (ring_module l)))
                    ==> sl2_coset_hom gm (ring_module l)
                         (group_mul (FST(sl2_coset_module gm (ring_module l)))
                                    w w') =
                        RESTRICTION gm
                         (\i. ring_add l
                               (sl2_coset_hom gm (ring_module l) w i)
                               (sl2_coset_hom gm (ring_module l) w' i))) /\
            (!a w. a IN ring_carrier l /\
                   w IN group_carrier(FST(sl2_coset_module gm
                                           (ring_module l)))
                   ==> sl2_coset_hom gm (ring_module l)
                        (SND(sl2_coset_module gm (ring_module l)) a w) =
                       RESTRICTION gm
                        (\i. ring_mul l a
                              (sl2_coset_hom gm (ring_module l) w i))) /\
            sl2_coset_hom gm (ring_module l)
             (group_id(FST(sl2_coset_module gm (ring_module l)))) =
            RESTRICTION gm (\i. ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_HOM_LINEAR) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gh") ASSUME_TAC) THEN
  USE_THEN "gh" (fun th ->
    REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
  REMOVE_THEN "gh" (ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP;
              RING_MODULE_COMPONENTS]);;

let MANIN_FORM_ANTISYM = prove
 (`!gm (l:A ring) x y.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) u gm | u |
                u IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x IN period_parabolic_homs gm (ring_module l) /\
        y IN period_parabolic_homs gm (ring_module l)
        ==> manin_form l gm y x = ring_neg l (manin_form l gm x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `x:int^2^2->A`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c':int^2^2->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `w':int^2^2->A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:int^2^2->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `w:int^2^2->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c':int^2^2->A`;
                 `c:int^2^2->A`; `w':int^2^2->A`; `w:int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_ANTISYM) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c':int^2^2->A`;
                 `w:int^2^2->A`] MANIN_FORM) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                 `w':int^2^2->A`] MANIN_FORM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let MANIN_FORM_IN_CARRIER = prove
 (`!(l:A ring) gm x y. manin_form l gm x y IN ring_carrier l`,
  REWRITE_TAC[manin_form; GROUP_COSET_PAIRING]);;

let MANIN_FORM_LINEAR = prove
 (`!gm (l:A ring).
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l)
        ==> (!x. x IN period_parabolic_homs gm (ring_module l)
                 ==> module_homomorphism l
                      ((subgroup_generated
                         (FST(product_module gm
                                (\s:int^2^2. ring_module l)))
                         (period_parabolic_homs gm (ring_module l)),
                        SND(product_module gm (\s:int^2^2. ring_module l))),
                       ring_module l)
                      (manin_form l gm x)) /\
            (!y. y IN period_parabolic_homs gm (ring_module l)
                 ==> module_homomorphism l
                      ((subgroup_generated
                         (FST(product_module gm
                                (\s:int^2^2. ring_module l)))
                         (period_parabolic_homs gm (ring_module l)),
                        SND(product_module gm (\s:int^2^2. ring_module l))),
                       ring_module l)
                      (\x. manin_form l gm x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        PERIOD_PARABOLIC_HOMS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE; FST; SND; RING_MODULE_COMPONENTS;
                  CONJUNCT2 SUBGROUP_GENERATED; MANIN_FORM_IN_CARRIER] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP;
              RING_MODULE_COMPONENTS] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
        PERIOD_PARABOLIC_HOMS_RING_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca")
   (CONJUNCTS_THEN2 (LABEL_TAC "cs") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`] SL2_COSET_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ua")
   (CONJUNCTS_THEN2 (LABEL_TAC "us") (K ALL_TAC))) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:int^2^2->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `x:int^2^2->A`]
          PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int^2^2->A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `(c:int^2^2->A) IN
      group_carrier(FST(sl2_coset_module gm (ring_module l)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(c:int^2^2->A) IN manin_symbols gm (ring_module l)` THEN
      SIMP_TAC[manin_symbols; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`y:int^2^2->A`; `y':int^2^2->A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
            PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y':int^2^2->A`]
            PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w':int^2^2->A` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->A` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      SUBGOAL_THEN
       `group_mul (FST(sl2_coset_module gm (ring_module (l:A ring)))) w w' IN
        group_carrier(FST(sl2_coset_module gm (ring_module l)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "ua" (MP_TAC o SPECL [`w:int^2^2->A`; `w':int^2^2->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "ca" (MP_TAC o SPECL [`y:int^2^2->A`; `y':int^2^2->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                     `group_mul (FST(sl2_coset_module gm
                                  (ring_module (l:A ring)))) w w'`]
            MANIN_FORM) THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                     `w:int^2^2->A`] MANIN_FORM) THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                     `w':int^2^2->A`] MANIN_FORM) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC SL2_COSET_PAIRING_RADD THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:int^2^2->A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
            PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->A` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`;
                     `ring_module (l:A ring)`] SL2_COSET_MODULE) THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
                 CONJUNCT1) THEN
      SUBGOAL_THEN
       `SND(sl2_coset_module gm (ring_module (l:A ring))) a w IN
        group_carrier(FST(sl2_coset_module gm (ring_module l)))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`l:A ring`; `FST(sl2_coset_module gm (ring_module (l:A ring)))`;
          `SND(sl2_coset_module gm (ring_module (l:A ring)))`]
         MODULE_SMUL) THEN
        ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "us" (MP_TAC o SPECL [`a:A`; `w:int^2^2->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REMOVE_THEN "cs" (MP_TAC o SPECL [`a:A`; `y:int^2^2->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                     `SND(sl2_coset_module gm (ring_module (l:A ring)))
                        a w`] MANIN_FORM) THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                     `w:int^2^2->A`] MANIN_FORM) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC SL2_COSET_PAIRING_RSMUL THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "lin") THEN X_GEN_TAC `y:int^2^2->A` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:int^2^2->A`; `x':int^2^2->A`] THEN STRIP_TAC THEN
    REMOVE_THEN "ca" (MP_TAC o SPECL [`x:int^2^2->A`; `x':int^2^2->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`;
                   `RESTRICTION gm
                     (\i:int^2^2. ring_add l ((x:int^2^2->A) i) (x' i))`]
          MANIN_FORM_ANTISYM) THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`;
                   `x:int^2^2->A`] MANIN_FORM_ANTISYM) THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`;
                   `x':int^2^2->A`] MANIN_FORM_ANTISYM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REMOVE_THEN "lin" (MP_TAC o SPEC `y:int^2^2->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:int^2^2->A`; `x':int^2^2->A`] o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_neg r (ring_add r a b) =
                    ring_add r (ring_neg r a) (ring_neg r b)`) THEN
    REWRITE_TAC[MANIN_FORM_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:int^2^2->A`] THEN STRIP_TAC THEN
    REMOVE_THEN "cs" (MP_TAC o SPECL [`a:A`; `x:int^2^2->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`;
                   `RESTRICTION gm
                     (\i:int^2^2. ring_mul l a ((x:int^2^2->A) i))`]
          MANIN_FORM_ANTISYM) THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`;
                   `x:int^2^2->A`] MANIN_FORM_ANTISYM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REMOVE_THEN "lin" (MP_TAC o SPEC `y:int^2^2->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `x:int^2^2->A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_neg r (ring_mul r a b) =
                    ring_mul r a (ring_neg r b)`) THEN
    ASM_REWRITE_TAC[MANIN_FORM_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* Unimodularity over a principal ideal domain l (Theorem A (A1); Lemma B2   *)
(* (c)). The kernel of w |-> u_w is saturated in the coset functions, so by  *)
(* the double annihilator a coset function orthogonal to all Manin symbols   *)
(* has u_w = 0; with the antisymmetry this is the injectivity of x |->       *)
(* b(x, .). The coset functions with parabolic u_w are a saturated           *)
(* submodule too: a linear form on the parabolic classes extends through     *)
(* the retraction to a linear form on all coset functions that vanishes on   *)
(* W^S + W^U, hence is the pairing with a Manin symbol c, and the form is    *)
(* b(iota c, .).                                                             *)
(* ------------------------------------------------------------------------- *)

let SL2_COSET_HOM_VALUES = prove
 (`!gm (l:A ring) w s.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        s IN gm
        ==> sl2_coset_hom gm (ring_module l) w s IN ring_carrier l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
                 `w:int^2^2->A`] SL2_COSET_HOM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; crossed_homomorphisms; IN_ELIM_THM;
                  RING_MODULE_COMPONENTS] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let SL2_COSET_HOM_EXTENSIONAL = prove
 (`!gm (M:B group#(A->B->B)) w. sl2_coset_hom gm M w IN EXTENSIONAL gm`,
  REWRITE_TAC[sl2_coset_hom; RESTRICTION_IN_EXTENSIONAL]);;

let SL2_COSET_HOM_PREIMAGE_SUBMODULE = prove
 (`!gm (l:A ring) q.
        gm subgroup_of special_linear_group integer_ring /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        submodule l (product_module gm (\x:int^2^2. ring_module l)) q
        ==> submodule l (sl2_coset_module gm (ring_module l))
             {w | w IN group_carrier(FST(sl2_coset_module gm
                                          (ring_module l))) /\
                  sl2_coset_hom gm (ring_module l) w IN q}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:A ring`; `FST(sl2_coset_module gm (ring_module (l:A ring)))`;
    `SND(sl2_coset_module gm (ring_module (l:A ring)))`;
    `FST(product_module gm (\x:int^2^2. ring_module (l:A ring)))`;
    `SND(product_module gm (\x:int^2^2. ring_module (l:A ring)))`;
    `sl2_coset_hom gm (ring_module (l:A ring))`; `q:(int^2^2->A)->bool`]
   SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SL2_COSET_HOM_LINEAR; MODULE_RING_MODULE;
               MODULE_PRODUCT_MODULE] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        SL2_COSET_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
             CONJUNCT1));;

let SL2_COSET_PAIRING_DOUBLE_ANNIHILATOR = prove
 (`!gm (l:A ring) n w.
        PID l /\ gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        submodule l (sl2_coset_module gm (ring_module l)) n /\
        (!a x. a IN ring_carrier l /\ ~(a = ring_0 l) /\
               x IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               SND(sl2_coset_module gm (ring_module l)) a x IN n
               ==> x IN n) /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        (!c. c IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
             (!k. k IN n
                  ==> group_coset_pairing (special_linear_group integer_ring)
                        gm l c k = ring_0 l)
             ==> group_coset_pairing (special_linear_group integer_ring)
                   gm l c w = ring_0 l)
        ==> w IN n`,
  REWRITE_TAC[sl2_coset_module;
              PID_GROUP_COSET_PAIRING_DOUBLE_ANNIHILATOR]);;

let SL2_COSET_RETRACTION = prove
 (`!gm (l:A ring) n.
        PID l /\ gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        submodule l (sl2_coset_module gm (ring_module l)) n /\
        (!a x. a IN ring_carrier l /\ ~(a = ring_0 l) /\
               x IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
               SND(sl2_coset_module gm (ring_module l)) a x IN n
               ==> x IN n)
        ==> ?p. module_homomorphism l
                 (sl2_coset_module gm (ring_module l),
                  sl2_coset_module gm (ring_module l)) p /\
                (!x. x IN group_carrier(FST(sl2_coset_module gm
                                             (ring_module l)))
                     ==> p x IN n) /\
                (!x. x IN n ==> p x = x)`,
  REWRITE_TAC[sl2_coset_module; PID_GROUP_COINDUCED_RETRACTION]);;

let MANIN_SYMBOLS_DOUBLE_ANNIHILATOR = prove
 (`!gm (l:A ring) w.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        PID l /\
        w IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        (!c. c IN manin_symbols gm (ring_module l)
             ==> group_coset_pairing (special_linear_group integer_ring) gm l
                   c w = ring_0 l)
        ==> sl2_coset_hom gm (ring_module l) w =
            RESTRICTION gm (\s. ring_0 l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL
   [`gm:int^2^2->bool`; `l:A ring`;
    `{v | v IN group_carrier(FST(sl2_coset_module gm
                                  (ring_module (l:A ring)))) /\
          sl2_coset_hom gm (ring_module l) v IN
          {RESTRICTION gm (\s:int^2^2. ring_0 l)}}`;
    `w:int^2^2->A`] SL2_COSET_PAIRING_DOUBLE_ANNIHILATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; SIMP_TAC[IN_ELIM_THM; IN_SING]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SL2_COSET_HOM_PREIMAGE_SUBMODULE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`l:A ring`;
      `FST(product_module gm (\x:int^2^2. ring_module (l:A ring)))`;
      `SND(product_module gm (\x:int^2^2. ring_module (l:A ring)))`]
     SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[PAIR] THEN
    SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE] THEN
    REWRITE_TAC[product_module; FST; PRODUCT_GROUP;
                RING_MODULE_COMPONENTS];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:int^2^2->A`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `gm:int^2^2->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; SL2_COSET_HOM_EXTENSIONAL] THEN
    X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    UNDISCH_TAC
     `sl2_coset_hom gm (ring_module l)
       (SND(sl2_coset_module gm (ring_module (l:A ring))) a x) =
      RESTRICTION gm (\s:int^2^2. ring_0 l)` THEN
    ASM_SIMP_TAC[SL2_COSET_HOM_CLAUSES] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `s:int^2^2`) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; SL2_COSET_HOM_VALUES];
    X_GEN_TAC `c:int^2^2->A` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kh")) THEN
    REMOVE_THEN "orth" MATCH_MP_TAC THEN
    MATCH_MP_TAC MANIN_SYMBOLS_EQ_ORTHOGONAL THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w1:int^2^2->A`; `w2:int^2^2->A`] THEN
    STRIP_TAC THEN REMOVE_THEN "kh" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL
     [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
      `group_mul (FST(sl2_coset_module gm (ring_module (l:A ring)))) w1 w2`]
     SL2_COSET_HOM_EQ_ID) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; GROUP_MUL; RING_MODULE_COMPONENTS] THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`w1:int^2^2->A`; `w2:int^2^2->A`] THEN
    ASM_REWRITE_TAC[]]);;

let MANIN_FORM_NONDEGENERATE = prove
 (`!gm (l:A ring) x.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) u gm | u |
                u IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        PID l /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x IN period_parabolic_homs gm (ring_module l) /\
        (!y. y IN period_parabolic_homs gm (ring_module l)
             ==> manin_form l gm x y = ring_0 l)
        ==> x = RESTRICTION gm (\s. ring_0 l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "t2") (CONJUNCTS_THEN2 (LABEL_TAC "t3")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "deg")))))))) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `x:int^2^2->A`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:int^2^2->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `w:int^2^2->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `w:int^2^2->A`]
        MANIN_SYMBOLS_DOUBLE_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `c1:int^2^2->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `manin_symbol_hom gm (ring_module (l:A ring)) c1 IN
    period_parabolic_homs gm (ring_module l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOL_HOM_PARABOLIC THEN EXISTS_TAC `l:A ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`;
                 `manin_symbol_hom gm (ring_module (l:A ring)) c1`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:int^2^2->A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REMOVE_THEN "deg" (MP_TAC o SPEC
   `manin_symbol_hom gm (ring_module (l:A ring)) c1`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                 `w1:int^2^2->A`] MANIN_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`;
                 `c1:int^2^2->A`; `w:int^2^2->A`; `w1:int^2^2->A`]
        MANIN_SYMBOLS_PAIRING_ANTISYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_NEG_EQ_0; GROUP_COSET_PAIRING]);;

let MANIN_FORM_REPRESENTATION = prove
 (`!gm (l:A ring) f.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        PID l /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        module_homomorphism l
         ((subgroup_generated
            (FST(product_module gm (\s:int^2^2. ring_module l)))
            (period_parabolic_homs gm (ring_module l)),
           SND(product_module gm (\s:int^2^2. ring_module l))),
          ring_module l) f
        ==> ?x. x IN period_parabolic_homs gm (ring_module l) /\
                !y. y IN period_parabolic_homs gm (ring_module l)
                    ==> f y = manin_form l gm x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "t2") (CONJUNCTS_THEN2 (LABEL_TAC "t3")
       MP_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        PERIOD_PARABOLIC_HOMS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND;
                  RING_MODULE_COMPONENTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gh") MP_TAC) THEN
  USE_THEN "gh" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  REMOVE_THEN "gh" (MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_MODULE_COMPONENTS;
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP;
              RING_MODULE_COMPONENTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") (LABEL_TAC "fa")) THEN
  DISCH_THEN(LABEL_TAC "f0") THEN DISCH_THEN(LABEL_TAC "fs") THEN
  MP_TAC(GEN `y:int^2^2->A` (ISPECL
   [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
   PERIOD_PARABOLIC_HOMS_REPRESENT)) THEN
  MP_TAC(GENL [`c:int^2^2->A`; `w:int^2^2->A`] (ISPECL
   [`gm:int^2^2->bool`; `l:A ring`; `c:int^2^2->A`; `w:int^2^2->A`]
   MANIN_FORM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "a5") THEN DISCH_THEN(LABEL_TAC "rep") THEN
  REMOVE_THEN "t2" (K ALL_TAC) THEN REMOVE_THEN "t3" (K ALL_TAC) THEN
  ABBREV_TAC
   `nn = {v | v IN group_carrier(FST(sl2_coset_module gm
                                      (ring_module (l:A ring)))) /\
              sl2_coset_hom gm (ring_module l) v IN
              period_parabolic_homs gm (ring_module l)}` THEN
  SUBGOAL_THEN
   `!v:int^2^2->A.
        v IN nn <=>
        v IN group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
        sl2_coset_hom gm (ring_module l) v IN
        period_parabolic_homs gm (ring_module l)`
  (LABEL_TAC "nn") THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `nn:(int^2^2->A)->bool`]
        SL2_COSET_RETRACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "nn" THEN
      MATCH_MP_TAC SL2_COSET_HOM_PREIMAGE_SUBMODULE THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_PERIOD_PARABOLIC_HOMS_PRODUCT THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:int^2^2->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `sl2_coset_hom gm (ring_module l)
         (SND(sl2_coset_module gm (ring_module (l:A ring))) a x) IN
        period_parabolic_homs gm (ring_module l)` THEN
      MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
            SL2_COSET_HOM_CLAUSES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:A`; `x:int^2^2->A`] o CONJUNCT1 o
        CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP PERIOD_PARABOLIC_HOMS_CROSSED th;
                    IN_ELIM_THM]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[RING_MODULE_COMPONENTS] THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SL2_COSET_HOM THEN EXISTS_TAC `l:A ring` THEN
        ASM_REWRITE_TAC[MODULE_RING_MODULE];
        X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:int^2^2`) THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        MP_TAC(ISPECL
         [`l:A ring`; `a:A`;
          `sl2_coset_hom gm (ring_module (l:A ring)) x s`]
         INTEGRAL_DOMAIN_MUL_EQ_0) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SL2_COSET_HOM_VALUES THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(int^2^2->A)->(int^2^2->A)`
   (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "pn") (LABEL_TAC "pi")))) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "pc") (LABEL_TAC "pa")) (LABEL_TAC "ps")) THEN
  SUBGOAL_THEN
   `!v:int^2^2->A.
        v IN group_carrier(FST(sl2_coset_module gm (ring_module l)))
        ==> (p:(int^2^2->A)->(int^2^2->A)) v IN
            group_carrier(FST(sl2_coset_module gm (ring_module l))) /\
            sl2_coset_hom gm (ring_module l) (p v) IN
            period_parabolic_homs gm (ring_module l)`
  (LABEL_TAC "pp") THENL
   [X_GEN_TAC `v:int^2^2->A` THEN DISCH_TAC THEN
    REMOVE_THEN "pn" (MP_TAC o SPEC `v:int^2^2->A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`] SL2_COSET_HOM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ua")
   (CONJUNCTS_THEN2 (LABEL_TAC "us") (LABEL_TAC "u0"))) THEN
  MP_TAC(ISPECL
   [`gm:int^2^2->bool`; `l:A ring`;
    `\v:int^2^2->A. (f:(int^2^2->A)->A)
                     (sl2_coset_hom gm (ring_module l)
                        ((p:(int^2^2->A)->(int^2^2->A)) v))`]
   SL2_COSET_PAIRING_RIESZ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE; RING_MODULE_COMPONENTS] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:int^2^2->A` THEN DISCH_TAC THEN
      USE_THEN "fc" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`v:int^2^2->A`; `v':int^2^2->A`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      USE_THEN "fa" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `v:int^2^2->A`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      USE_THEN "fs" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int^2^2->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "cf"))) THEN
  SUBGOAL_THEN
   `RESTRICTION gm (\i:int^2^2. ring_0 (l:A ring)) IN
    period_parabolic_homs gm (ring_module l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`]
          PERIOD_PARABOLIC_HOMS_RING_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:int^2^2->A) IN manin_symbols gm (ring_module l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOLS_EQ_ORTHOGONAL THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`w1:int^2^2->A`; `w2:int^2^2->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `sl2_coset_hom gm (ring_module l)
       (group_mul (FST(sl2_coset_module gm (ring_module (l:A ring))))
                  w1 w2) =
      RESTRICTION gm (\i:int^2^2. ring_0 (l:A ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`;
        `group_mul (FST(sl2_coset_module gm (ring_module (l:A ring))))
                   w1 w2`] SL2_COSET_HOM_EQ_ID) THEN
      ASM_SIMP_TAC[MODULE_RING_MODULE; RING_MODULE_COMPONENTS; GROUP_MUL] THEN
      DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`w1:int^2^2->A`; `w2:int^2^2->A`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `k = group_mul (FST(sl2_coset_module gm (ring_module (l:A ring))))
                    w1 w2` THEN
    SUBGOAL_THEN
     `(k:int^2^2->A) IN
      group_carrier(FST(sl2_coset_module gm (ring_module l)))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "cf" (MP_TAC o SPEC `k:int^2^2->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(p:(int^2^2->A)->(int^2^2->A)) k = k` SUBST1_TAC THENL
     [REMOVE_THEN "pi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `manin_symbol_hom gm (ring_module (l:A ring)) c` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOL_HOM_PARABOLIC THEN EXISTS_TAC `l:A ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  X_GEN_TAC `y:int^2^2->A` THEN DISCH_TAC THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `y:int^2^2->A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REMOVE_THEN "a5" (MP_TAC o SPECL [`c:int^2^2->A`; `w:int^2^2->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "cf" (MP_TAC o SPEC `w:int^2^2->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(p:(int^2^2->A)->(int^2^2->A)) w = w` SUBST1_TAC THENL
   [REMOVE_THEN "pi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma B7 = Theorem A (A2): the transfer is adjoint to the restriction.    *)
(* For gm' inside gm (both containing -I) the pushforward of a Manin symbol  *)
(* of gm' is a Manin symbol of gm, and iota of it is the transfer of iota    *)
(* (the pushforward of the cocycle of c is the cocycle of the pushforward).  *)
(* Then b(tr x', y) = <pr_* c', w> = <c', w> = b'(x', res y).                *)
(* ------------------------------------------------------------------------- *)

let MANIN_SYMBOL_HOM_TRANSFER = prove
 (`!r gm gm' (M:B group#(A->B->B)) c.
        gm subgroup_of special_linear_group integer_ring /\
        gm' subgroup_of special_linear_group integer_ring /\
        gm' SUBSET gm /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm' /\ module r M /\
        FINITE
         {left_coset (subgroup_generated (special_linear_group integer_ring)
                        gm) u gm' | u | u IN gm} /\
        c IN manin_symbols gm' M
        ==> group_coset_pushforward (special_linear_group integer_ring)
              gm gm' (FST M) c IN manin_symbols gm M /\
            manin_symbol_hom gm M
             (group_coset_pushforward (special_linear_group integer_ring)
                gm gm' (FST M) c) =
            RESTRICTION gm
             (\s. group_sum (FST M)
                   {left_coset (subgroup_generated
                                 (special_linear_group integer_ring) gm)
                               u gm' | u | u IN gm}
                   (\q. manin_symbol_hom gm' M c
                         (group_transfer_element
                           (subgroup_generated
                             (special_linear_group integer_ring) gm) s q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `gm':int^2^2->bool`; `M:B group#(A->B->B)`;
                 `c:int^2^2->B`] MANIN_SYMBOL_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = manin_symbol_cocycle gm' (M:B group#(A->B->B)) c` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPEC `&1:int`))))) THEN
  SIMP_TAC[GROUP_ZPOW_1; SL2_S_T] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
    (!x:int^2^2. x IN gm
                 ==> x IN group_carrier(special_linear_group integer_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  STRIP_ASSUME_TAC SL2_S_T THEN
  ASSUME_TAC(CONJUNCT1 SL2_INTEGER_NEG_CENTRAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `gm':int^2^2->bool`; `M:B group#(A->B->B)`;
    `z:int^2^2->int^2^2->B`] CROSSED_HOMOMORPHISMS_COSET_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN
  ABBREV_TAC
   `zp = RESTRICTION (group_carrier(special_linear_group integer_ring))
          (\a. group_coset_pushforward (special_linear_group integer_ring)
                 gm gm' (FST(M:B group#(A->B->B)))
                 ((z:int^2^2->int^2^2->B) a))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(special_linear_group integer_ring)
        ==> (zp:int^2^2->int^2^2->B) a =
            group_coset_pushforward (special_linear_group integer_ring)
              gm gm' (FST(M:B group#(A->B->B))) (z a)`
  (LABEL_TAC "zp") THENL
   [EXPAND_TAC "zp" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coset_pushforward (special_linear_group integer_ring) gm gm'
      (FST(M:B group#(A->B->B)))
      (group_id(FST(sl2_coset_module gm' M))) =
    group_id(FST(sl2_coset_module gm M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `gm':int^2^2->bool`; `M:B group#(A->B->B)`]
     GROUP_COSET_PUSHFORWARD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM sl2_coset_module; group_module_homomorphism;
                    MODULE_HOMOMORPHISM_GEN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o CONJUNCT1 o
      CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:int^2^2->bool`; `M:B group#(A->B->B)`;
                 `zp:int^2^2->int^2^2->B`] MANIN_SYMBOLS_OF_COCYCLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[manin_symbol_hom] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `s:int^2^2` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `special_linear_group integer_ring:(int^2^2)group`;
    `gm:int^2^2->bool`; `gm':int^2^2->bool`; `M:B group#(A->B->B)`;
    `z:int^2^2->int^2^2->B`; `s:int^2^2`]
   GROUP_TRANSFER_COSET_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[GSYM sl2_coset_module] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (gm:int^2^2->bool)`;
    `gm':int^2^2->bool`; `s:int^2^2`; `q:int^2^2->bool`]
   GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED; RESTRICTION]);;

let MANIN_FORM_TRANSFER = prove
 (`!gm gm' (l:A ring) x' y.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        gm' subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm' | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm' /\
        gm' SUBSET gm /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x' IN period_parabolic_homs gm' (ring_module l) /\
        y IN period_parabolic_homs gm (ring_module l)
        ==> RESTRICTION gm
             (\s. group_sum (FST(ring_module l))
                   {left_coset (subgroup_generated
                                 (special_linear_group integer_ring) gm)
                               u gm' |
                    u | u IN gm}
                   (\q. x'(group_transfer_element
                            (subgroup_generated
                              (special_linear_group integer_ring) gm) s q)))
            IN period_parabolic_homs gm (ring_module l) /\
            manin_form l gm
             (RESTRICTION gm
               (\s. group_sum (FST(ring_module l))
                     {left_coset (subgroup_generated
                                   (special_linear_group integer_ring) gm)
                                 u gm' |
                      u | u IN gm}
                     (\q. x'(group_transfer_element
                              (subgroup_generated
                                (special_linear_group integer_ring) gm) s q))))
             y =
            manin_form l gm' x' (RESTRICTION gm' y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gm':int^2^2->bool`; `l:A ring`; `x':int^2^2->A`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':int^2^2->A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`; `y:int^2^2->A`]
        PERIOD_PARABOLIC_HOMS_REPRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int^2^2->A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                 `gm:int^2^2->bool`; `gm':int^2^2->bool`]
        FINITE_LEFT_COSETS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `gm':int^2^2->bool`;
                 `ring_module (l:A ring)`; `c':int^2^2->A`]
        MANIN_SYMBOL_HOM_TRANSFER) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MANIN_SYMBOL_HOM_PARABOLIC THEN EXISTS_TAC `l:A ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `gm':int^2^2->bool`;
                 `ring_module (l:A ring)`; `w:int^2^2->A`]
        SL2_COSET_HOM_RESTRICTION) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `RESTRICTION gm' (y:int^2^2->A) IN
    period_parabolic_homs gm' (ring_module l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PERIOD_PARABOLIC_HOMS_RESTRICTION THEN
    EXISTS_TAC `gm:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c':int^2^2->A) IN
    group_carrier(FST(sl2_coset_module gm' (ring_module l))) /\
    group_coset_pushforward (special_linear_group integer_ring) gm gm'
      (FST(ring_module (l:A ring))) c' IN
    group_carrier(FST(sl2_coset_module gm (ring_module l)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(c':int^2^2->A) IN manin_symbols gm' (ring_module l)`;
      `group_coset_pushforward (special_linear_group integer_ring) gm gm'
         (FST(ring_module (l:A ring))) (c':int^2^2->A) IN
       manin_symbols gm (ring_module l)`] THEN
    SIMP_TAC[manin_symbols; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`;
                 `group_coset_pushforward (special_linear_group integer_ring)
                    gm gm' (FST(ring_module (l:A ring))) (c':int^2^2->A)`;
                 `w:int^2^2->A`] MANIN_FORM) THEN
  MP_TAC(ISPECL [`gm':int^2^2->bool`; `l:A ring`; `c':int^2^2->A`;
                 `w:int^2^2->A`] MANIN_FORM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  TRANS_TAC EQ_TRANS
   `group_coset_pairing (special_linear_group integer_ring) gm l
      (w:int^2^2->A)
      (group_coset_pushforward (special_linear_group integer_ring) gm gm'
        (FST(ring_module (l:A ring))) c')` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SL2_COSET_PAIRING_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_coset_pairing (special_linear_group integer_ring) gm' l
      (w:int^2^2->A) c'` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `gm:int^2^2->bool`; `gm':int^2^2->bool`; `l:A ring`;
      `w:int^2^2->A`; `c':int^2^2->A`] GROUP_COSET_PAIRING_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[GSYM sl2_coset_module];
    MATCH_MP_TAC SL2_COSET_PAIRING_SYM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The injectivity of x |-> b(x, .) as an implication between equalities,    *)
(* and Theorem A (A1), (A2) over the integers, each as one statement: the    *)
(* form manin_form integer_ring gm is bilinear, antisymmetric and            *)
(* unimodular on the parabolic classes, and the transfer is adjoint to the   *)
(* restriction.                                                              *)
(* ------------------------------------------------------------------------- *)

let MANIN_FORM_INJECTIVE = prove
 (`!gm (l:A ring) x x'.
        gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) u gm | u |
                u IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm /\
        PID l /\
        (!v. v IN ring_carrier l /\ ring_add l v v = ring_0 l
             ==> v = ring_0 l) /\
        (!v. v IN ring_carrier l /\ ring_add l v (ring_add l v v) = ring_0 l
             ==> v = ring_0 l) /\
        x IN period_parabolic_homs gm (ring_module l) /\
        x' IN period_parabolic_homs gm (ring_module l) /\
        (!y. y IN period_parabolic_homs gm (ring_module l)
             ==> manin_form l gm x y = manin_form l gm x' y)
        ==> x = x'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `gm:int^2^2->bool`; `ring_module (l:A ring)`]
        PERIOD_PARABOLIC_HOMS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  ABBREV_TAC
   `pg = subgroup_generated
          (FST(product_module gm (\s:int^2^2. ring_module (l:A ring))))
          (period_parabolic_homs gm (ring_module l))` THEN
  DISCH_THEN(LABEL_TAC "pc") THEN
  MP_TAC(ISPECL [`pg:(int^2^2->A)group`; `x:int^2^2->A`; `x':int^2^2->A`]
        GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_id pg = RESTRICTION gm (\s:int^2^2. ring_0 (l:A ring))`
  SUBST1_TAC THENL
   [EXPAND_TAC "pg" THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; product_module; FST;
                PRODUCT_GROUP; RING_MODULE_COMPONENTS];
    ALL_TAC] THEN
  MATCH_MP_TAC MANIN_FORM_NONDEGENERATE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [USE_THEN "pc" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_DIV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:int^2^2->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`gm:int^2^2->bool`; `l:A ring`] MANIN_FORM_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int^2^2->A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:int^2^2->A`; `x':int^2^2->A`] o
    MATCH_MP GROUP_HOMOMORPHISM_DIV o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `manin_form (l:A ring) gm x y = manin_form l gm x' y`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(ring_module (l:A ring))`;
                 `manin_form (l:A ring) gm x' y`] GROUP_DIV_REFL) THEN
  REWRITE_TAC[RING_MODULE_COMPONENTS; MANIN_FORM_IN_CARRIER]);;

let MANIN_FORM_INTEGER_UNIMODULAR = prove
 (`!gm. gm subgroup_of special_linear_group integer_ring /\
        FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                x IN group_carrier(special_linear_group integer_ring)} /\
        ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm
        ==> (!x. x IN period_parabolic_homs gm (ring_module integer_ring)
                 ==> module_homomorphism integer_ring
                      ((subgroup_generated
                         (FST(product_module gm
                               (\s:int^2^2. ring_module integer_ring)))
                         (period_parabolic_homs gm (ring_module integer_ring)),
                        SND(product_module gm
                             (\s:int^2^2. ring_module integer_ring))),
                       ring_module integer_ring)
                      (manin_form integer_ring gm x)) /\
            (!x y. x IN period_parabolic_homs gm (ring_module integer_ring) /\
                   y IN period_parabolic_homs gm (ring_module integer_ring)
                   ==> manin_form integer_ring gm y x =
                       --(manin_form integer_ring gm x y)) /\
            (!x x'. x IN period_parabolic_homs gm (ring_module integer_ring) /\
                    x' IN period_parabolic_homs gm
                           (ring_module integer_ring) /\
                    (!y. y IN period_parabolic_homs gm
                               (ring_module integer_ring)
                         ==> manin_form integer_ring gm x y =
                             manin_form integer_ring gm x' y)
                    ==> x = x') /\
            (!f. module_homomorphism integer_ring
                  ((subgroup_generated
                     (FST(product_module gm
                           (\s:int^2^2. ring_module integer_ring)))
                     (period_parabolic_homs gm (ring_module integer_ring)),
                    SND(product_module gm
                         (\s:int^2^2. ring_module integer_ring))),
                   ring_module integer_ring) f
                 ==> ?x. x IN period_parabolic_homs gm
                               (ring_module integer_ring) /\
                         !y. y IN period_parabolic_homs gm
                                   (ring_module integer_ring)
                             ==> f y = manin_form integer_ring gm x y)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `PID integer_ring /\
    (!v. v IN ring_carrier integer_ring /\
         ring_add integer_ring v v = ring_0 integer_ring
         ==> v = ring_0 integer_ring) /\
    (!v. v IN ring_carrier integer_ring /\
         ring_add integer_ring v (ring_add integer_ring v v) =
         ring_0 integer_ring
         ==> v = ring_0 integer_ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PID_INTEGER_RING; INTEGER_RING; IN_UNIV] THEN
    CONJ_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`gm:int^2^2->bool`; `integer_ring`] MANIN_FORM_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gm:int^2^2->bool`; `integer_ring`; `x:int^2^2->int`;
                   `y:int^2^2->int`] MANIN_FORM_ANTISYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INTEGER_RING];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MANIN_FORM_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`gm:int^2^2->bool`; `integer_ring`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MANIN_FORM_REPRESENTATION THEN
    ASM_REWRITE_TAC[]]);;

let MANIN_FORM_INTEGER_TRANSFER = prove
 (`!gm gm' x' y.
        (gm subgroup_of special_linear_group integer_ring /\
         FINITE {left_coset (special_linear_group integer_ring) x gm | x |
                 x IN group_carrier(special_linear_group integer_ring)} /\
         ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm) /\
        (gm' subgroup_of special_linear_group integer_ring /\
         FINITE {left_coset (special_linear_group integer_ring) x gm' | x |
                 x IN group_carrier(special_linear_group integer_ring)} /\
         ring_mat2 (--(&1)) (&0) (&0) (--(&1)) IN gm') /\
        gm' SUBSET gm /\
        x' IN period_parabolic_homs gm' (ring_module integer_ring) /\
        y IN period_parabolic_homs gm (ring_module integer_ring)
        ==> RESTRICTION gm
             (\s. group_sum (FST(ring_module integer_ring))
                   {left_coset (subgroup_generated
                                 (special_linear_group integer_ring) gm)
                               u gm' |
                    u | u IN gm}
                   (\q. x'(group_transfer_element
                            (subgroup_generated
                              (special_linear_group integer_ring) gm) s q)))
            IN period_parabolic_homs gm (ring_module integer_ring) /\
            manin_form integer_ring gm
             (RESTRICTION gm
               (\s. group_sum (FST(ring_module integer_ring))
                     {left_coset (subgroup_generated
                                   (special_linear_group integer_ring) gm)
                                 u gm' |
                      u | u IN gm}
                     (\q. x'(group_transfer_element
                              (subgroup_generated
                                (special_linear_group integer_ring) gm) s q))))
             y =
            manin_form integer_ring gm' x' (RESTRICTION gm' y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MANIN_FORM_TRANSFER THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  CONJ_TAC THEN INT_ARITH_TAC);;

the_interface := manin_form_saved_interface;;
type_invention_error := manin_form_saved_tie;;
