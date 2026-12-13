(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE SIZE OF THE GOOD PART   *)
(* OF A PAIR OF SUBGROUPS OF THE TORSION AT RESIDUE GENUS 0.                 *)
(*                                                                           *)
(* The setting of FLT/mg_cover_isotropy_weil.ml: J = curve_pic0 (k,l) h      *)
(* for a covering with two components at residue genus 0 over a base of      *)
(* characteristic 0, n not 0 in the residue field, G[n] the good classes     *)
(* killed by n, e a divisorial Weil pairing of the level n. G[n] is          *)
(* isotropic and CARD G[n]^2 = CARD J[n]. This file draws the consequences   *)
(* for the parts of J[n]: for subgroups wa, wb of J[n] such that no class    *)
(* of wb other than 1 is orthogonal to wa, the good classes of wa times the  *)
(* good classes of wb number at most CARD wa; and for an idempotent          *)
(* endomorphism ep of J[n] that keeps G[n], the good classes fixed by ep     *)
(* times the good classes orthogonal to the kernel of ep number exactly as   *)
(* many as the classes of J[n] fixed by ep. The theorems:                    *)
(*  - general lemmas: GROUP_ROOT_PAIRING_QUOTIENT_KERNEL_CARD_LE (a pairing  *)
(*    of finite groups G, H into roots of unity that is trivial on a         *)
(*    subgroup c of H: CARD G * CARD c <= CARD H * CARD (left kernel)),      *)
(*    CURVE_WEIL_TRIVIAL_SUBGROUP_CARD_LE (the same for subgroups of J[n]    *)
(*    and the Weil pairing), GROUP_IDEMPOTENT_FIXED_KERNEL (the fixed        *)
(*    elements and the kernel of an idempotent endomorphism of a subgroup),  *)
(*    CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_EQ_1;                               *)
(*  - CURVE_COVER_GOOD_TORSION_IDEMPOTENT_CARD: the equality for an          *)
(*    idempotent endomorphism;                                               *)
(*  - CURVE_COVER_GOOD_TORSION_PAIR_CARD_LE: the inequality for a pair.      *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and type_invention_error at its end.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let mg_cover_isotropy_size_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_isotropy_weil.ml";;
type_invention_error := true;;

let mg_cover_isotropy_size_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two finite groups G, H (H abelian), a map e into a ring that is           *)
(* multiplicative in each argument with values among the powers of an        *)
(* element zeta of multiplicative order n, and a subgroup c of H on which e  *)
(* is trivial: CARD G * CARD c <= CARD H * CARD (the left kernel of e). The  *)
(* case c = {1} is GROUP_ROOT_PAIRING_KERNEL_CARD_LE of                      *)
(* FLT/mg_weil_card.ml, which is applied here to the quotient group H        *)
(* / c.                                                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_ROOT_PAIRING_QUOTIENT_KERNEL_CARD_LE =
  let arith = prove
   (`!a q j k c h. a <= q * j /\ j <= k /\ q * c = h ==> a * c <= h * k`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(q * j) * c:num` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL];
      GEN_REWRITE_TAC LAND_CONV
       [AC MULT_AC `(q * j) * c = (q * c) * j:num`] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL]]) in
  prove
 (`!(G:A group) (H:B group) (r:C ring) (e:A->B->C) zeta n c.
        ~(n = 0) /\ abelian_group H /\
        FINITE(group_carrier G) /\ FINITE(group_carrier H) /\
        zeta IN ring_carrier r /\ ring_order r zeta = n /\
        (!x a. x IN group_carrier G /\ a IN group_carrier H
               ==> ?i. ring_pow r zeta i = e x a) /\
        (!x a b. x IN group_carrier G /\ a IN group_carrier H /\
                 b IN group_carrier H
                 ==> e x (group_mul H a b) = ring_mul r (e x a) (e x b)) /\
        (!x y a. x IN group_carrier G /\ y IN group_carrier G /\
                 a IN group_carrier H
                 ==> e (group_mul G x y) a = ring_mul r (e x a) (e y a)) /\
        c subgroup_of H /\
        (!x a. x IN group_carrier G /\ a IN c ==> e x a = ring_1 r)
        ==> CARD(group_carrier G) * CARD c <=
            CARD(group_carrier H) *
            CARD {x | x IN group_carrier G /\
                      !a. a IN group_carrier H ==> e x a = ring_1 r}`,
  REPEAT GEN_TAC THEN INTRO_TAC "nz ab fg fh zc zo pw mr ml cs triv" THEN
  SUBGOAL_THEN `(c:B->bool) normal_subgroup_of H` (LABEL_TAC "cn") THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  USE_THEN "cs" (LABEL_TAC "csub" o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  (* a representative of a coset pairs as every element of the coset *)
  SUBGOAL_THEN
   `!a. a IN group_carrier H
        ==> (@a'. a' IN right_coset H c (a:B)) IN group_carrier H /\
            !x. x IN group_carrier G
                ==> (e:A->B->C) x (@a'. a' IN right_coset H c a) = e x a`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(@a'. a' IN right_coset H c (a:B)) IN right_coset H c a`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:B` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`@a'. a' IN right_coset H c (a:B)`,`a1:B`) THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier H` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "pw" (MP_TAC o SPECL [`x:A`; `a:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (ASSUME_TAC o SYM)) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  (* the pairing on the quotient group H / c *)
  MP_TAC(ISPECL
   [`G:A group`; `quotient_group H (c:B->bool)`; `r:C ring`;
    `\(x:A) (u:B->bool). (e:A->B->C) x (@a'. a' IN u)`; `zeta:C`; `n:num`]
    GROUP_ROOT_PAIRING_KERNEL_CARD_LE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; FINITE_QUOTIENT_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 FORALL_IN_GSPEC; GROUP_SETMUL_RIGHT_COSET; GROUP_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC arith THEN
    EXISTS_TAC (lhand(rand(concl th))) THEN
    EXISTS_TAC (rand(rand(concl th))) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `right_coset H c (a:B)`) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(G:A group)` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
    MP_TAC(ISPECL [`H:B group`; `c:B->bool`] LAGRANGE_THEOREM_RIGHT) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the Weil pairing on the torsion of the Jacobian of a curve   *)
(* over an algebraically closed field of characteristic 0 (the setting of    *)
(* FLT/mg_weil_orth.ml): for subgroups ga, hb of J[n] and a subgroup c       *)
(* of hb with e x y = 1 for x in c and y in ga,                              *)
(*   CARD ga * CARD c <= CARD hb * CARD {y in ga | e x y = 1 for x in hb}.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_TRIVIAL_SUBGROUP_CARD_LE = prove
 (`!k l (h:A->B) n e ga hb c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ga subgroup_of curve_pic0 (k,l) h /\
        (!y. y IN ga
             ==> group_pow (curve_pic0 (k,l) h) y n =
                 group_id(curve_pic0 (k,l) h)) /\
        hb subgroup_of curve_pic0 (k,l) h /\
        (!x. x IN hb
             ==> group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)) /\
        c subgroup_of curve_pic0 (k,l) h /\ c SUBSET hb /\
        (!x y. x IN c /\ y IN ga ==> e x y = ring_1 k)
        ==> FINITE ga /\ FINITE hb /\
            CARD ga * CARD c <=
            CARD hb * CARD {y | y IN ga /\ !x. x IN hb ==> e x y = ring_1 k}`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let x = `x:(B->bool)frag->bool` and y = `y:(B->bool)frag->bool`
  and a = `a:(B->bool)frag->bool` and b = `b:(B->bool)frag->bool` in
  let tset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h)}` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac chz fex ex co nz pe gs gt hs ht cs ch triv" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`FINITE:(((B->bool)frag->bool)->bool)->bool`,tset))
  (LABEL_TAC "tf") THENL
   [USE_THEN "ex" (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CURVE_PIC0_TORSION_FINITE THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ga
         ==> y IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
             group_pow (curve_pic0 (k,l) h) y n =
             group_id(curve_pic0 (k,l) h)) /\
    (!x. x IN hb
         ==> x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h))`
  (CONJUNCTS_THEN2 (LABEL_TAC "gin") (LABEL_TAC "hin")) THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ga:((B->bool)frag->bool)->bool) /\
    FINITE(hb:((B->bool)frag->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC tset THEN
    USE_THEN "tf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  (* the four clauses on the pairing with its arguments exchanged *)
  SUBGOAL_THEN
   `(!x a. x IN ga /\ a IN hb
           ==> ?i. ring_pow k zeta i =
                   (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) a x) /\
    (!x a b. x IN ga /\ a IN hb /\ b IN hb
             ==> e (group_mul (curve_pic0 (k:A ring,l:B ring) (h:A->B)) a b)
                   x = ring_mul k (e a x) (e b x)) /\
    (!x y a. x IN ga /\ y IN ga /\ a IN hb
             ==> e a (group_mul (curve_pic0 (k,l) h) x y) =
                 ring_mul k (e a x) (e a y)) /\
    (!x a. x IN ga /\ a IN c ==> e a x = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [x; a] THEN STRIP_TAC THEN
      MP_TAC(ISPECL (pvs @ [a; x; `zeta:A`])
        CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_POW_EXISTS) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [x; a; b] THEN STRIP_TAC THEN
      MP_TAC(ISPECL (pvs @ [a; b; x])
        CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [x; y; a] THEN STRIP_TAC THEN
      MP_TAC(ISPECL (pvs @ [a; x; y])
        CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "triv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (curve_pic0 (k:A ring,l:B ring) (h:A->B))
       (ga:((B->bool)frag->bool)->bool)`;
    `subgroup_generated (curve_pic0 (k:A ring,l:B ring) (h:A->B))
       (hb:((B->bool)frag->bool)->bool)`;
    `k:A ring`;
    `\(y:(B->bool)frag->bool) (x:(B->bool)frag->bool).
        (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) x y`;
    `zeta:A`; `n:num`; `c:((B->bool)frag->bool)->bool`]
   GROUP_ROOT_PAIRING_QUOTIENT_KERNEL_CARD_LE) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  USE_THEN "gs" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  USE_THEN "hs" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_CURVE_PIC0;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A map f that is an idempotent endomorphism of a subgroup t of a group G,  *)
(* and a subgroup s of t that f maps into itself: the elements of s fixed by *)
(* f and the elements of s that f maps to 1 are subgroups, f maps x / f x to *)
(* 1 for x in t, and if s is finite the product of the two numbers is CARD   *)
(* s.                                                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_IDEMPOTENT_FIXED_KERNEL = prove
 (`!G (f:A->A) t s.
        t subgroup_of G /\
        (!x. x IN t ==> f x IN t /\ f (f x) = f x) /\
        (!x y. x IN t /\ y IN t
               ==> f (group_mul G x y) = group_mul G (f x) (f y)) /\
        s subgroup_of G /\ s SUBSET t /\ (!x. x IN s ==> f x IN s)
        ==> {x | x IN s /\ f x = x} subgroup_of G /\
            {x | x IN s /\ f x = group_id G} subgroup_of G /\
            (!x. x IN t ==> f (group_div G x (f x)) = group_id G) /\
            (FINITE s
             ==> CARD {x | x IN s /\ f x = x} *
                 CARD {x | x IN s /\ f x = group_id G} = CARD s)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ts fc fm ss st fs" THEN
  ABBREV_TAC `H = subgroup_generated G (t:A->bool)` THEN
  SUBGOAL_THEN `group_carrier(H:A group) = t` (LABEL_TAC "hc") THENL
   [EXPAND_TAC "H" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (H,H) (f:A->A)` (LABEL_TAC "hom") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    EXPAND_TAC "H" THEN REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) (group_id G) = group_id G /\
    (!x. x IN t ==> f (group_inv G x) = group_inv G (f x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "fid") (LABEL_TAC "finv")) THENL
   [USE_THEN "hom" MP_TAC THEN REWRITE_TAC[group_homomorphism] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ss" (STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of; SUBSET]) THEN
  USE_THEN "st" (ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL [`x:A`; `(f:A->A) x`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`H:A group`; `H:A group`; `f:A->A`; `s:A->bool`]
      CARD_IMAGE_SUBGROUP_KERNEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
      ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (f:A->A) s = {x | x IN s /\ f x = x} /\
      s INTER group_kernel (H,H) f = {x | x IN s /\ f x = group_id G}`
    (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:A` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:A`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        ASM_SIMP_TAC[];
        STRIP_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[group_kernel; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      ASM_SMT_TAC[SUBSET]]]);;

(* ------------------------------------------------------------------------- *)
(* e y x = 1 exactly when e x y = 1, for classes killed by n.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_EQ_1 = prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> (e y x = ring_1 k <=> e x y = ring_1 k)`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let x = `x:(B->bool)frag->bool` and y = `y:(B->bool)frag->bool` in
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL (pvs @ [y; x]) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV);
    MP_TAC(ISPECL (pvs @ [x; y]) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV)] THEN
  ASM_REWRITE_TAC[RING_INV_1]);;

(* ========================================================================= *)
(* 1. THE SIZE FOR AN IDEMPOTENT ENDOMORPHISM OF J[n].                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let ep be an idempotent endomorphism of J[n] that keeps G[n], W the       *)
(* classes of J[n] fixed by ep, K its kernel, P the classes of G[n] that are *)
(* orthogonal to K (e x y = 1 for x in K). Then                              *)
(*     CARD (W INTER G[n]) * CARD P = CARD W.                                *)
(* Proof: CARD J[n] = CARD W * CARD K and CARD G[n] = CARD (W INTER G[n]) *  *)
(* CARD (K INTER G[n]). The pairing of G[n] with K is trivial on K INTER     *)
(* G[n] (isotropy) and its kernel in G[n] is P: CARD G[n] * CARD (K INTER    *)
(* G[n]) <= CARD K * CARD P. The pairing of P with W is trivial on W INTER   *)
(* G[n] and has no kernel in P (a class orthogonal to W and to K is          *)
(* orthogonal to J[n]): CARD P * CARD (W INTER G[n]) <= CARD W. With CARD    *)
(* G[n]^2 = CARD J[n] the two inequalities give the equality.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_TORSION_IDEMPOTENT_CARD =
  let arith2 = prove
   (`!a p w k kg gn t j.
        w * k = t /\ a * kg = gn /\ t = gn * gn /\ ~(gn = 0) /\
        gn * kg <= k * p /\ p * a <= w * j /\ j <= 1
        ==> a * p = w`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2
     (LABEL_TAC "h2") (CONJUNCTS_THEN2 (LABEL_TAC "h3") (CONJUNCTS_THEN2
       (LABEL_TAC "h4") (CONJUNCTS_THEN2 (LABEL_TAC "h5")
         (CONJUNCTS_THEN2 (LABEL_TAC "h6") (LABEL_TAC "h7"))))))) THEN
    SUBGOAL_THEN `p * a <= w` (LABEL_TAC "h8") THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `w * j:num` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `w = w * 1`] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL];
      ALL_TAC] THEN
    SUBGOAL_THEN `w * k <= (a * p) * k` MP_TAC THENL
     [USE_THEN "h1" SUBST1_TAC THEN USE_THEN "h3" SUBST1_TAC THEN
      USE_THEN "h2" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
      REWRITE_TAC[AC MULT_AC `(a * kg) * gn = a * (gn * kg):num`;
                  AC MULT_AC `(a * p) * k = a * (k * p):num`] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL];
      ALL_TAC] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN
    SUBGOAL_THEN `~(k = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      REMOVE_THEN "h1" MP_TAC THEN REMOVE_THEN "h3" SUBST1_TAC THEN
      REWRITE_TAC[MULT_CLAUSES] THEN
      GEN_REWRITE_TAC ONCE_DEPTH_CONV [EQ_SYM_EQ] THEN
      ASM_REWRITE_TAC[MULT_EQ_0];
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]) in
  let jg = `curve_pic0 (k:A ring,l:B ring) (h:A->B)` in
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let ep = `ep:((B->bool)frag->bool)->(B->bool)frag->bool` in
  let y = `y:(B->bool)frag->bool` and z = `z:(B->bool)frag->bool` in
  let tset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h)}`
  and gset =
   `{x | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) x /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h)}`
  and wset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h) /\
         (ep:((B->bool)frag->bool)->(B->bool)frag->bool) x = x}`
  and kset =
   `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h) /\
         (ep:((B->bool)frag->bool)->(B->bool)frag->bool) x =
         group_id(curve_pic0 (k,l) h)}`
  and wg =
   `{x | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) x /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h) /\
         (ep:((B->bool)frag->bool)->(B->bool)frag->bool) x = x}`
  and kg =
   `{x | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) x /\
         group_pow (curve_pic0 (k,l) h) x n =
         group_id(curve_pic0 (k,l) h) /\
         (ep:((B->bool)frag->bool)->(B->bool)frag->bool) x =
         group_id(curve_pic0 (k,l) h)}`
  and pset =
   `{y | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) y /\
         group_pow (curve_pic0 (k,l) h) y n =
         group_id(curve_pic0 (k,l) h) /\
         !x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h) /\
             (ep:((B->bool)frag->bool)->(B->bool)frag->bool) x =
             group_id(curve_pic0 (k,l) h)
             ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) x y =
                 ring_1 k}`
  and lset =
   `{a | curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
           (fb:C ring,s) (dom1,pm1) (dom2,pm2) a /\
         group_pow (curve_pic0 (k,l) h) a n =
         group_id(curve_pic0 (k,l) h) /\
         !z. z IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) z n =
             group_id(curve_pic0 (k,l) h) /\
             (ep:((B->bool)frag->bool)->(B->bool)frag->bool) z =
             group_id(curve_pic0 (k,l) h)
             ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) a z =
                 ring_1 k}` in
  let cardt = `CARD:(((B->bool)frag->bool)->bool)->num` in
  prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (ig:(B->B)#(A->A)->bool) n e ep.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ring_char k = 0 /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1)
                    (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (?c. ~(c = 0) /\
          !j x. ~(ring_of_num fb j = ring_0 fb) /\
                x IN group_carrier(curve_pic0 (k,l) h) /\
                group_pow (curve_pic0 (k,l) h) x j =
                group_id(curve_pic0 (k,l) h) /\
                (!sg tg. (sg,tg) IN ig
                         ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
                ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                      (dom2,pm2) (group_pow (curve_pic0 (k,l) h) x c)) /\
     ~(ring_of_num fb n = ring_0 fb) /\
     curve_divisorial_weil_pairing (k,l) h n e /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
          ==> ep x IN group_carrier(curve_pic0 (k,l) h) /\
              group_pow (curve_pic0 (k,l) h) (ep x) n =
              group_id(curve_pic0 (k,l) h) /\
              ep (ep x) = ep x) /\
     (!x y. x IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h) x n =
            group_id(curve_pic0 (k,l) h) /\
            y IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h) y n =
            group_id(curve_pic0 (k,l) h)
            ==> ep (group_mul (curve_pic0 (k,l) h) x y) =
                group_mul (curve_pic0 (k,l) h) (ep x) (ep y)) /\
     (!x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
          group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
          ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                (ep x))
     ==> CARD {x | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) x /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id(curve_pic0 (k,l) h) /\
                   ep x = x} *
         CARD {y | curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) y /\
                   group_pow (curve_pic0 (k,l) h) y n =
                   group_id(curve_pic0 (k,l) h) /\
                   !x. x IN group_carrier(curve_pic0 (k,l) h) /\
                       group_pow (curve_pic0 (k,l) h) x n =
                       group_id(curve_pic0 (k,l) h) /\
                       ep x = group_id(curve_pic0 (k,l) h)
                       ==> e x y = ring_1 k} =
         CARD {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id(curve_pic0 (k,l) h) /\
                   ep x = x}`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov ch g0 ine fxe nn pe epc epm epg" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "ch" (fun ch ->
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP CURVE_COVER_WEIL_SETTING (CONJ cov ch))))) THEN
  SUBGOAL_THEN `~(n = 0)` (LABEL_TAC "n0") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "nn" MP_TAC THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "gp" (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 th) THEN
    LABEL_TAC "gss" (SPEC `n:num`
     (MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    CURVE_PIC0_TORSION_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tsub") THEN
  (* isotropy and the count *)
  MP_TAC(SPEC_ALL CURVE_COVER_GOOD_TORSION_ISOTROPIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "iso") THEN
  MP_TAC(SPEC_ALL CURVE_COVER_GENUS_ZERO_TORSION_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "gf" (el 1 c) THEN LABEL_TAC "tf" (el 3 c) THEN
    LABEL_TAC "sq" (SYM(REWRITE_RULE[EXP_2] (el 5 c))) THEN
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(cardt,gset),`0`)))
    (LABEL_TAC "gpos") THENL
     [REWRITE_TAC[el 2 c; EXP_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  SUBGOAL_THEN
   (mk_icomb(mk_icomb(`(SUBSET):(A->bool)->(A->bool)->bool`,gset),tset))
  (LABEL_TAC "gst") THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the fixed classes and the kernel of ep, in J[n] and in G[n] *)
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; GSYM CONJ_ASSOC]
   (ISPECL [jg; ep; tset; tset] GROUP_IDEMPOTENT_FIXED_KERNEL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "ws" (el 0 c) THEN LABEL_TAC "ks" (el 1 c) THEN
    LABEL_TAC "kdiv" (el 2 c) THEN
    USE_THEN "tf" (fun tf -> LABEL_TAC "wk" (MATCH_MP (el 3 c) tf))) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; GSYM CONJ_ASSOC]
   (ISPECL [jg; ep; tset; gset] GROUP_IDEMPOTENT_FIXED_KERNEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "wgs" (el 0 c) THEN LABEL_TAC "kgs" (el 1 c) THEN
    USE_THEN "gf" (fun gf -> LABEL_TAC "agk" (MATCH_MP (el 3 c) gf))) THEN
  (* the partner P is a subgroup: it is a left orthogonal as well *)
  SUBGOAL_THEN
   (mk_icomb(mk_icomb(`(subgroup_of):(A->bool)->A group->bool`,pset),jg))
  (LABEL_TAC "ps") THENL
   [SUBGOAL_THEN (mk_eq(pset,lset)) SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC y THEN
      ASM_CASES_TAC
       `curve_cover_good_class (k:A ring,l:B ring) (h:A->B) v
          (fb:C ring,s) (dom1,pm1) (dom2,pm2) y` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC
       `group_pow (curve_pic0 (k:A ring,l:B ring) (h:A->B)) y n =
        group_id(curve_pic0 (k,l) h)` THEN
      ASM_REWRITE_TAC[] THEN
      EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC z THEN STRIP_TAC THENL
       [MP_TAC(ISPECL (pvs @ [z; y])
          CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_EQ_1);
        MP_TAC(ISPECL (pvs @ [y; z])
          CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_EQ_1)] THEN
      (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[IN_ELIM_THM]
       (INST [kset,`fs:((B->bool)frag->bool)->bool`]
         (SPEC_ALL CURVE_COVER_GOOD_ORTHOGONAL_SUBGROUP))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  (* the pairing of G[n] with K is trivial on K INTER G[n] *)
  MP_TAC(ISPECL (pvs @ [gset; kset; kg])
    CURVE_WEIL_TRIVIAL_SUBGROUP_CARD_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ge" o
    REWRITE_RULE[IN_ELIM_THM; GSYM CONJ_ASSOC] o CONJUNCT2 o CONJUNCT2) THEN
  (* the pairing of P with W is trivial on W INTER G[n] *)
  MP_TAC(ISPECL (pvs @ [pset; wset; wg])
    CURVE_WEIL_TRIVIAL_SUBGROUP_CARD_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "le" o CONJUNCT2 o CONJUNCT2) THEN
  (* and it has no kernel in P *)
  USE_THEN "le" (fun th -> SUBGOAL_THEN
   (mk_binop `(<=):num->num->bool` (rand(rand(concl th))) `1`)
   (LABEL_TAC "kle")) THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC (mk_comb(cardt,mk_icomb(mk_icomb(
      `(INSERT):A->(A->bool)->(A->bool)`,
      mk_icomb(`group_id:A group->A`,jg)),
      `{}:((B->bool)frag->bool)->bool`))) THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_SING; LE_REFL]] THEN
    MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SING] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC y THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC [el 3 pvs; el 4 pvs] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC z THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ep:((B->bool)frag->bool)->(B->bool)frag->bool) z IN
      group_carrier(curve_pic0 (k:A ring,l:B ring) (h:A->B)) /\
      group_pow (curve_pic0 (k,l) h) (ep z) n =
      group_id(curve_pic0 (k,l) h) /\
      ep (ep z) = ep z`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (curve_pic0 (k:A ring,l:B ring) (h:A->B)) z
        ((ep:((B->bool)frag->bool)->(B->bool)frag->bool) z) IN
      group_carrier(curve_pic0 (k,l) h) /\
      group_pow (curve_pic0 (k,l) h)
        (group_div (curve_pic0 (k,l) h) z (ep z)) n =
      group_id(curve_pic0 (k,l) h) /\
      ep (group_div (curve_pic0 (k,l) h) z (ep z)) =
      group_id(curve_pic0 (k,l) h) /\
      group_mul (curve_pic0 (k,l) h)
        (group_div (curve_pic0 (k,l) h) z (ep z)) (ep z) = z`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [jg; tset; z; mk_comb(ep,z)] IN_SUBGROUP_DIV) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [USE_THEN "kdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                     GROUP_MUL_RID; GROUP_INV]];
      ALL_TAC] THEN
    MP_TAC(ISPECL (pvs @
     [`group_div (curve_pic0 (k:A ring,l:B ring) (h:A->B)) z
         ((ep:((B->bool)frag->bool)->(B->bool)frag->bool) z)`;
      mk_comb(ep,z); y]) CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  USE_THEN "wk" (fun wk -> USE_THEN "agk" (fun agk ->
    USE_THEN "sq" (fun sq -> USE_THEN "gpos" (fun gpos ->
      USE_THEN "ge" (fun ge -> USE_THEN "le" (fun le ->
        USE_THEN "kle" (fun kle -> ACCEPT_TAC(MATCH_MP arith2
         (CONJ wk (CONJ agk (CONJ sq (CONJ gpos
           (CONJ ge (CONJ le kle)))))))))))))));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_isotropy_size_saved_interface;;
type_invention_error := mg_cover_isotropy_size_saved_tie;;
