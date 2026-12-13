(* ========================================================================= *)
(* THE CYCLIC SUBGROUPS OF AN ELLIPTIC CURVE WITH TRANSCENDENTAL INVARIANT   *)
(* AND THE ROOTS OF THE MODULAR POLYNOMIAL.                                  *)
(*                                                                           *)
(* Let k0 be a field, (c,m) modular polynomial data of level N whose         *)
(* polynomial is irreducible over the field of rational functions over k0,   *)
(* kf a field over k0 in which N is not 0, E a Weierstrass curve over kf     *)
(* with discriminant not 0 whose invariant j is transcendental over k0, and  *)
(* om a field over kf over which E has N^2 points killed by N. Then there is *)
(* a map th of the cyclic subgroups of N elements of E over om, one to one   *)
(* onto the roots in om of the modular polynomial at j, with th (sg hs) =    *)
(* sg (th hs) for the automorphisms sg of om over kf (CYCLIC_ROOTS_DESCENT). *)
(*                                                                           *)
(*  - EC_CYCLIC_SUBGROUPS_TRANSFER: for two curves over algebraically closed *)
(*    fields and a homomorphism of their groups of points that is one to     *)
(*    one and carries the invariants of the quotients by the subgroups of N  *)
(*    elements along a map u,                                                *)
(*    "the invariant is one to one from the cyclic subgroups of N elements   *)
(*    into a set" passes from the first curve to the second.                 *)
(*  - CYCLIC_ROOTS_ALGEBRAICALLY_CLOSED: over an algebraically closed field  *)
(*    L over kf the invariant of the quotient is a bijection of the cyclic   *)
(*    subgroups of N elements of E over L onto the roots in L (from the      *)
(*    model of FLT/mg_cyclic_roots_model.ml by an embedding of its           *)
(*    field into L, a change of variables, and the two counts).              *)
(*  - CYCLIC_ROOTS_DESCENT: the statement over om with th hs the element of  *)
(*    om whose image in an algebraic closure L of om is the invariant of the *)
(*    quotient of E over L by the image of hs (it is fixed by the            *)
(*    automorphisms of L over om and separable over om, so it lies in om).   *)
(* Between them: CYCLIC_ROOTS_TRANSPORT (from a model to the curve over L)   *)
(* and CYCLIC_ROOTS_RATIONAL (the invariant of the quotient by a set of      *)
(* points over om, when it is a root, lies in om).                           *)
(*                                                                           *)
(* The irreducibility of the modular polynomial over the field of rational   *)
(* functions over k0 is an antecedent wherever it is used.                   *)
(*                                                                           *)
(* General lemmas: CYCLIC_SUBGROUP_MONOMORPHIC_TORSION_PREIMAGE (a cyclic    *)
(* subgroup of n elements is the image of one under a homomorphism that is   *)
(* one to one, when the elements killed by n are values; a companion of      *)
(* CYCLIC_SUBGROUP_MONOMORPHIC_PREIMAGE of FLT/mg_x0moduli_base.ml,          *)
(* which this file does not load), EC_TORSION_MAP_SURJECTIVE (the points     *)
(* killed by N over an algebraically closed field come from a field over     *)
(* which there are N^2 of them) and EC_MAP_COMMUTING_SQUARE (point maps of   *)
(* two pairs of maps with equal composites).                                 *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_cyclic_roots_transfer_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cyclic_roots_model.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckecfibre.ml";;

let mg_cyclic_roots_transfer_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (FLT/eccyclicpsi.ml) Two Weierstrass curves over algebraically            *)
(* closed fields whose characteristics do not divide N, and a homomorphism   *)
(* f of the first group of points into the second that is one to one: every  *)
(* cyclic subgroup of N elements of the second curve is the image of one of  *)
(* the first (both curves have dedekind_psi N of them). So if the invariant  *)
(* of the quotient by a subgroup of N elements goes along a map u, and on    *)
(* the first curve it is one to one from the cyclic ones into a set S1 that  *)
(* u maps one to one into S2, then on the second curve it is one to one      *)
(* from them into S2.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_CYCLIC_SUBGROUPS_TRANSFER = prove
 (`!(F1:A ring) (F2:B ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 N f u
    (S1:A->bool) (S2:B->bool).
        algebraically_closed_field F1 /\ algebraically_closed_field F2 /\
        a1 IN ring_carrier F1 /\ a2 IN ring_carrier F1 /\
        a3 IN ring_carrier F1 /\ a4 IN ring_carrier F1 /\
        a6 IN ring_carrier F1 /\
        b1 IN ring_carrier F2 /\ b2 IN ring_carrier F2 /\
        b3 IN ring_carrier F2 /\ b4 IN ring_carrier F2 /\
        b6 IN ring_carrier F2 /\
        ~(ec_disc (F1,a1,a2,a3,a4,a6) = ring_0 F1) /\
        ~(ec_disc (F2,b1,b2,b3,b4,b6) = ring_0 F2) /\
        ~(ring_char F1 divides N) /\ ~(ring_char F2 divides N) /\
        group_homomorphism
         (ec_group (F1,a1,a2,a3,a4,a6),ec_group (F2,b1,b2,b3,b4,b6)) f /\
        (!p q. p IN group_carrier (ec_group (F1,a1,a2,a3,a4,a6)) /\
               q IN group_carrier (ec_group (F1,a1,a2,a3,a4,a6)) /\
               f p = f q
               ==> p = q) /\
        (!H. H subgroup_of ec_group (F1,a1,a2,a3,a4,a6) /\ H HAS_SIZE N
             ==> ec_jinv (ec_velu (F2,b1,b2,b3,b4,b6) (IMAGE f H)) =
                 u (ec_jinv (ec_velu (F1,a1,a2,a3,a4,a6) H))) /\
        (!H. H subgroup_of ec_group (F1,a1,a2,a3,a4,a6) /\
             cyclic_group
              (subgroup_generated (ec_group (F1,a1,a2,a3,a4,a6)) H) /\
             H HAS_SIZE N
             ==> ec_jinv (ec_velu (F1,a1,a2,a3,a4,a6) H) IN S1) /\
        (!H H'. H subgroup_of ec_group (F1,a1,a2,a3,a4,a6) /\
                cyclic_group
                 (subgroup_generated (ec_group (F1,a1,a2,a3,a4,a6)) H) /\
                H HAS_SIZE N /\
                H' subgroup_of ec_group (F1,a1,a2,a3,a4,a6) /\
                cyclic_group
                 (subgroup_generated (ec_group (F1,a1,a2,a3,a4,a6)) H') /\
                H' HAS_SIZE N /\
                ec_jinv (ec_velu (F1,a1,a2,a3,a4,a6) H) =
                ec_jinv (ec_velu (F1,a1,a2,a3,a4,a6) H')
                ==> H = H') /\
        (!x. x IN S1 ==> u x IN S2) /\
        (!x y. x IN S1 /\ y IN S1 /\ u x = u y ==> x = y)
        ==> (!H. H subgroup_of ec_group (F2,b1,b2,b3,b4,b6) /\
                 cyclic_group
                  (subgroup_generated (ec_group (F2,b1,b2,b3,b4,b6)) H) /\
                 H HAS_SIZE N
                 ==> ec_jinv (ec_velu (F2,b1,b2,b3,b4,b6) H) IN S2) /\
            (!H H'. H subgroup_of ec_group (F2,b1,b2,b3,b4,b6) /\
                    cyclic_group
                     (subgroup_generated (ec_group (F2,b1,b2,b3,b4,b6)) H) /\
                    H HAS_SIZE N /\
                    H' subgroup_of ec_group (F2,b1,b2,b3,b4,b6) /\
                    cyclic_group
                     (subgroup_generated (ec_group (F2,b1,b2,b3,b4,b6)) H') /\
                    H' HAS_SIZE N /\
                    ec_jinv (ec_velu (F2,b1,b2,b3,b4,b6) H) =
                    ec_jinv (ec_velu (F2,b1,b2,b3,b4,b6) H')
                    ==> H = H')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 16 l)) THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i l))
     ["hom",16; "inj",17; "eqv",18; "in1",19; "inj1",20; "s12",21;
      "uinj",22]) THEN
  SUBGOAL_THEN
   `!H2. H2 subgroup_of ec_group (F2:B ring,b1,b2,b3,b4,b6) /\
         cyclic_group
          (subgroup_generated (ec_group (F2,b1,b2,b3,b4,b6)) H2) /\
         H2 HAS_SIZE N
         ==> ?H1. (H1 subgroup_of ec_group (F1:A ring,a1,a2,a3,a4,a6) /\
                   cyclic_group
                    (subgroup_generated (ec_group (F1,a1,a2,a3,a4,a6)) H1) /\
                   H1 HAS_SIZE N) /\
                  IMAGE (f:(A#A)option->(B#B)option) H1 = H2`
  (LABEL_TAC "surj") THENL
   [MP_TAC(ISPECL
     [`{H | H subgroup_of ec_group (F1:A ring,a1,a2,a3,a4,a6) /\
            cyclic_group
             (subgroup_generated (ec_group (F1,a1,a2,a3,a4,a6)) H) /\
            H HAS_SIZE N}`;
      `{H | H subgroup_of ec_group (F2:B ring,b1,b2,b3,b4,b6) /\
            cyclic_group
             (subgroup_generated (ec_group (F2,b1,b2,b3,b4,b6)) H) /\
            H HAS_SIZE N}`;
      `IMAGE (f:(A#A)option->(B#B)option)`]
     SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC EC_FINITE_CYCLIC_SUBGROUPS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC EC_FINITE_CYCLIC_SUBGROUPS THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`F1:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `N:num`]
         EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI) THEN
        MP_TAC(ISPECL
         [`F2:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `N:num`]
         EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `H:(A#A)option->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE THEN
        EXISTS_TAC `ec_group (F1:A ring,a1,a2,a3,a4,a6)` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`x:(A#A)option->bool`; `y:(A#A)option->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`f:(A#A)option->(B#B)option`;
        `group_carrier (ec_group (F1:A ring,a1,a2,a3,a4,a6))`]
       INJECTIVE_ON_IMAGE) THEN
      USE_THEN "inj" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `H2:(B#B)option->bool` THEN STRIP_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC `H2:(B#B)option->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `H1:(A#A)option->bool`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    USE_THEN "eqv" (MP_TAC o SPEC `H1:(A#A)option->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "s12" MATCH_MP_TAC THEN USE_THEN "in1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`H2:(B#B)option->bool`; `H3:(B#B)option->bool`] THEN
  STRIP_TAC THEN
  USE_THEN "surj" (MP_TAC o SPEC `H2:(B#B)option->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H1:(A#A)option->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "e1"))) THEN
  USE_THEN "surj" (MP_TAC o SPEC `H3:(B#B)option->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H4:(A#A)option->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "e2"))) THEN
  SUBGOAL_THEN `(H1:(A#A)option->bool) = H4` ASSUME_TAC THENL
   [USE_THEN "inj1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "uinj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "in1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "in1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "eqv" (fun th ->
        MP_TAC(MATCH_MP th (CONJ
         (ASSUME
           `(H4:(A#A)option->bool) subgroup_of
            ec_group (F1:A ring,a1,a2,a3,a4,a6)`)
         (ASSUME `(H4:(A#A)option->bool) HAS_SIZE N`))) THEN
        MP_TAC(MATCH_MP th (CONJ
         (ASSUME
           `(H1:(A#A)option->bool) subgroup_of
            ec_group (F1:A ring,a1,a2,a3,a4,a6)`)
         (ASSUME `(H1:(A#A)option->bool) HAS_SIZE N`)))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        REWRITE_TAC[SYM th1; SYM th2]))];
    ALL_TAC] THEN
  USE_THEN "e1" (SUBST1_TAC o SYM) THEN
  USE_THEN "e2" (SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* (Library/grouptheory.ml) A cyclic subgroup k of n elements of G' is the   *)
(* image of a cyclic subgroup of n elements of G under a homomorphism f      *)
(* that is one to one, as soon as every element of G' killed by n is a       *)
(* value of f. (A generator of k is killed by n; the subgroup generated by   *)
(* a preimage of it will do.)                                                *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_MONOMORPHIC_TORSION_PREIMAGE = prove
 (`!(G:A group) (G':B group) f k n.
        group_homomorphism (G,G') f /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
               ==> x = y) /\
        k subgroup_of G' /\ cyclic_group (subgroup_generated G' k) /\
        k HAS_SIZE n /\
        (!y. y IN group_carrier G' /\ group_pow G' y n = group_id G'
             ==> ?x. x IN group_carrier G /\ f x = y)
        ==> ?h. h subgroup_of G /\ cyclic_group (subgroup_generated G h) /\
                h HAS_SIZE n /\ IMAGE f h = k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 2 l; el 3 l] THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [HAS_SIZE] (el 4 l)) THEN
    LABEL_TAC "inj" (el 1 l) THEN LABEL_TAC "tors" (el 5 l)) THEN
  SUBGOAL_THEN `(k:B->bool) SUBSET group_carrier G'` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G' (k:B->bool)) = k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `cyclic_group (subgroup_generated G' (k:B->bool))` THEN
  GEN_REWRITE_TAC LAND_CONV [cyclic_group] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G' {y:B}) = k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G':B group`; `{y:B}`; `k:B->bool`]
      SUBGROUP_GENERATED_IDEMPOT) THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G'` ASSUME_TAC THENL
   [UNDISCH_TAC `(k:B->bool) SUBSET group_carrier G'` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G' (y:B) n = group_id G'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G':B group`; `y:B`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_POW_ELEMENT_ORDER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tors" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `group_carrier (subgroup_generated G {x:A})` THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
              SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
              CYCLIC_GROUP_GENERATED] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) (group_carrier (subgroup_generated G {x})) = k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `G':B group`; `f:A->B`; `{x:A}`]
      SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A->B`; `group_carrier (subgroup_generated G {x:A})`; `n:num`]
   HAS_SIZE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `{x:A}`]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[HAS_SIZE]]);;

(* ========================================================================= *)
(* THE CURVE OVER AN ALGEBRAICALLY CLOSED FIELD.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* From a model to the curve: let l be algebraically closed and algebraic    *)
(* over Fr by G, t = G X, with the invariant of the quotient one to one from *)
(* the cyclic subgroups of N elements of ec_ofj l t into the roots of the    *)
(* polynomial of the data at t. Then for a Weierstrass curve over kf with    *)
(* discriminant not 0 and invariant j transcendental over k0, and an         *)
(* algebraically closed field L over kf by w, the invariant of the quotient  *)
(* is a bijection of the cyclic subgroups of N elements of the curve over L  *)
(* onto the roots in L of the polynomial at w j. (l embeds into L over Fr;   *)
(* the curve of invariant w j is the given curve after a change of           *)
(* variables; both sets have dedekind_psi N elements.)                       *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_TRANSPORT = prove
 (`!(k0:A ring) N (c:num->num->int) m (l:E ring) G t (kf:B ring) (L:D ring)
    i1 w a1 a2 a3 a4 a6.
        field k0 /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        algebraically_closed_field l /\
        algebraic_extension (fraction_ring (poly_ring k0 (:1)),l) G /\
        G (ring_fractionate (poly_ring k0 (:1))
            {y | ring_regular (poly_ring k0 (:1)) y} (poly_var k0 one)) = t /\
        (!H. H subgroup_of ec_group (ec_ofj l t) /\
             cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) H) /\
             H HAS_SIZE N
             ==> ec_jinv (ec_velu (ec_ofj l t) H) IN ring_carrier l /\
                 ring_zpoly2 l c m t
                  (ec_jinv (ec_velu (ec_ofj l t) H)) = ring_0 l) /\
        (!H H'. H subgroup_of ec_group (ec_ofj l t) /\
                cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) H) /\
                H HAS_SIZE N /\
                H' subgroup_of ec_group (ec_ofj l t) /\
                cyclic_group
                 (subgroup_generated (ec_group (ec_ofj l t)) H') /\
                H' HAS_SIZE N /\
                ec_jinv (ec_velu (ec_ofj l t) H) =
                ec_jinv (ec_velu (ec_ofj l t) H')
                ==> H = H') /\
        field kf /\ algebraically_closed_field L /\
        ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,L) w /\
        ~(ring_of_num kf N = ring_0 kf) /\
        a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
        a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
        a6 IN ring_carrier kf /\
        ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
        transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6))
        ==> (!H. H subgroup_of ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                 cyclic_group
                  (subgroup_generated
                    (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                 H HAS_SIZE N
                 ==> ec_jinv (ec_velu (L,w a1,w a2,w a3,w a4,w a6) H)
                     IN ring_carrier L /\
                     ring_zpoly2 L c m (w (ec_jinv (kf,a1,a2,a3,a4,a6)))
                      (ec_jinv
                        (ec_velu
                          (L,w a1,w a2,w a3,w a4,w a6) H)) = ring_0 L) /\
            (!H H'. H subgroup_of ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                    H HAS_SIZE N /\
                    H' subgroup_of ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H') /\
                    H' HAS_SIZE N /\
                    ec_jinv
                     (ec_velu
                       (L,w a1,w a2,w a3,w a4,w a6) H) =
                    ec_jinv
                     (ec_velu
                       (L,w a1,w a2,w a3,w a4,w a6) H')
                    ==> H = H') /\
            (!y. y IN ring_carrier L /\
                 ring_zpoly2 L c m (w (ec_jinv (kf,a1,a2,a3,a4,a6))) y =
                 ring_0 L
                 ==> ?H. (H subgroup_of
                            ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                          cyclic_group
                           (subgroup_generated
                             (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                          H HAS_SIZE N) /\
                         ec_jinv
                          (ec_velu
                            (L,w a1,w a2,w a3,w a4,w a6) H) = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 l)) THEN
    LABEL_TAC "m1" (el 8 l) THEN LABEL_TAC "m2" (el 9 l) THEN
    MAP_EVERY ASSUME_TAC (snd(chop_list 10 l))) THEN
  SUBGOAL_THEN `field (l:E ring) /\ field (L:D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (k0:A ring,kf:B ring) i1 /\
    ring_monomorphism (kf,L:D ring) w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC `jv = ec_jinv (kf:B ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `(jv:B) IN ring_carrier kf` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k0:A ring,kf:B ring) i1 jv` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k0:A ring) N = ring_0 k0)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `i1:A->B`) THEN
    ASM_REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k0:A ring,L:D ring) ((w:B->D) o (i1:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `kf:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->D) jv IN ring_carrier L` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `kf:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k0:A ring,L:D ring) ((w:B->D) o (i1:A->B)) (w jv)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k0:A ring,kf:B ring) i1 jv` THEN
    ASM_REWRITE_TAC[transcendental_over] THEN
    MP_TAC(ISPECL
     [`i1:A->B`; `w:B->D`; `k0:A ring`; `kf:B ring`; `L:D ring`; `jv:B`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_char (L:D ring) divides N) /\ ~(ring_of_num L N = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPECL [`kf:B ring`; `L:D ring`; `w:B->D`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (k0:A ring,L:D ring) ((w:B->D) o (i1:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((w:B->D) jv = ring_0 L) /\ ~(w jv = ring_of_num L 1728)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `L:D ring`; `(w:B->D) o (i1:A->B)`; `(w:B->D) jv`]
     TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `L:D ring`; `(w:B->D) o (i1:A->B)`; `(w:B->D) jv`]
   RATFUNC_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `gL:(((1->num)->A)#((1->num)->A)->bool)->D` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `frc = ring_fractionate (poly_ring (k0:A ring) (:1))
            {y | ring_regular (poly_ring k0 (:1)) y}` THEN
  SUBGOAL_THEN
   `(frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
     (poly_var (k0:A ring) one) IN
    ring_carrier (fraction_ring (poly_ring k0 (:1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k0:A ring) (:1)` THEN
    REWRITE_TAC[POLY_VAR_UNIV] THEN EXPAND_TAC "frc" THEN
    SIMP_TAC[MATCH_MP RATFUNC_BASICS (ASSUME `field (k0:A ring)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (fraction_ring (poly_ring (k0:A ring) (:1)),L:D ring)
     gL /\
    ring_homomorphism (fraction_ring (poly_ring k0 (:1)),l:E ring) G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring (poly_ring (k0:A ring) (:1))`; `l:E ring`; `L:D ring`;
    `G:(((1->num)->A)#((1->num)->A)->bool)->E`;
    `gL:(((1->num)->A)#((1->num)->A)->bool)->D`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:E->D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_monomorphism (l:E ring,L:D ring) ph` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:E->D) t = w (jv:B)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `(frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
      (poly_var (k0:A ring) one)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:E) IN ring_carrier l` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(t:E) = G ((frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                 (poly_var (k0:A ring) one))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((t:E) = ring_0 l) /\ ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `ph:E->D`) THEN
    ASM_REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (l:E ring,L:D ring) ph`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (l:E ring,L:D ring) ph`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:E ring`; `L:D ring`; `ph:E->D`; `t:E`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:E`; `c2:E`; `c3:E`; `c4:E`; `c6:E`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `ec_ofj (l:E ring) t = (l,c1,c2,c3,c4,c6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `~(ec_disc (l:E ring,c1,c2,c3,c4,c6) = ring_0 l) /\
    ~(ec_disc (L:D ring,(ph:E->D) c1,ph c2,ph c3,ph c4,ph c6) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:E ring`; `t:E`] EC_OFJ_DISC_UNIT) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      MP_TAC(ISPECL [`L:D ring`; `(w:B->D) jv`] EC_OFJ_DISC_UNIT) THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (l:E ring) divides N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:E ring`; `L:D ring`; `ph:E->D`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:E->D) c1 IN ring_carrier L /\ ph c2 IN ring_carrier L /\
    ph c3 IN ring_carrier L /\ ph c4 IN ring_carrier L /\
    ph c6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:E ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (l:E ring,c1,c2,c3,c4,c6),
      ec_group (L:D ring,(ph:E->D) c1,ph c2,ph c3,ph c4,ph c6))
     (ec_map ph)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN group_carrier (ec_group (l:E ring,c1,c2,c3,c4,c6)) /\
          q IN group_carrier (ec_group (l,c1,c2,c3,c4,c6)) /\
          ec_map (ph:E->D) p = ec_map ph q
          ==> p = q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:E ring`; `c1:E`; `c2:E`; `c3:E`; `c4:E`; `c6:E`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:E ring`; `L:D ring`; `ph:E->D`; `c1:E`; `c2:E`; `c3:E`; `c4:E`;
      `c6:E`; `p:(E#E)option`; `q:(E#E)option`]
     EC_MAP_MONOMORPHISM_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!H. H subgroup_of ec_group (l:E ring,c1,c2,c3,c4,c6) /\ H HAS_SIZE N
        ==> ec_jinv
             (ec_velu (L:D ring,(ph:E->D) c1,ph c2,ph c3,ph c4,ph c6)
               (IMAGE (ec_map ph) H)) =
            ph (ec_jinv (ec_velu (l,c1,c2,c3,c4,c6) H))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_JINV_MONOMORPHISM THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!H. H subgroup_of ec_group (l:E ring,c1,c2,c3,c4,c6) /\
        cyclic_group (subgroup_generated (ec_group (l,c1,c2,c3,c4,c6)) H) /\
        H HAS_SIZE N
        ==> ec_jinv (ec_velu (l,c1,c2,c3,c4,c6) H) IN
            {z | z IN ring_carrier l /\ ring_zpoly2 l c m t z = ring_0 l}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "m1" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN {z | z IN ring_carrier l /\
                  ring_zpoly2 (l:E ring) c m t z = ring_0 l}
        ==> (ph:E->D) x IN
            {z | z IN ring_carrier L /\
                 ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:E` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:E ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`l:E ring`; `L:D ring`; `ph:E->D`; `c:num->num->int`; `m:num`;
        `t:E`; `x:E`] RING_ZPOLY2_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN {z | z IN ring_carrier l /\
                    ring_zpoly2 (l:E ring) c m t z = ring_0 l} /\
          y IN {z | z IN ring_carrier l /\ ring_zpoly2 l c m t z = ring_0 l} /\
          (ph:E->D) x = ph y
          ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `ring_monomorphism (l:E ring,L:D ring) ph` THEN
    REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:E ring`; `L:D ring`; `c1:E`; `c2:E`; `c3:E`; `c4:E`; `c6:E`;
    `(ph:E->D) c1`; `(ph:E->D) c2`; `(ph:E->D) c3`; `(ph:E->D) c4`;
    `(ph:E->D) c6`; `N:num`; `ec_map (ph:E->D)`; `ph:E->D`;
    `{z | z IN ring_carrier l /\ ring_zpoly2 (l:E ring) c m t z = ring_0 l}`;
    `{z | z IN ring_carrier L /\
          ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L}`]
   EC_CYCLIC_SUBGROUPS_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in2") (LABEL_TAC "inj2")) THEN
  SUBGOAL_THEN
   `(w:B->D) a1 IN ring_carrier L /\ w a2 IN ring_carrier L /\
    w a3 IN ring_carrier L /\ w a4 IN ring_carrier L /\
    w a6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (L:D ring,(w:B->D) a1,w a2,w a3,w a4,w a6) = ring_0 L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kf:B ring`; `L:D ring`; `w:B->D`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_jinv (L:D ring,(ph:E->D) c1,ph c2,ph c3,ph c4,ph c6) =
    ec_jinv (L,(w:B->D) a1,w a2,w a3,w a4,w a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:D ring`; `(w:B->D) jv`] EC_OFJ_JINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`kf:B ring`; `L:D ring`; `w:B->D`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`] EC_JINV_MAP_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:D ring`; `(ph:E->D) c1`; `(ph:E->D) c2`; `(ph:E->D) c3`;
    `(ph:E->D) c4`; `(ph:E->D) c6`; `(w:B->D) a1`; `(w:B->D) a2`;
    `(w:B->D) a3`; `(w:B->D) a4`; `(w:B->D) a6`] EC_JINV_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_isomorphic; LEFT_IMP_EXISTS_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC [`u0:D`; `r0:D`; `s0:D`; `t0:D`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:D ring`; `(ph:E->D) c1`; `(ph:E->D) c2`; `(ph:E->D) c3`;
    `(ph:E->D) c4`; `(ph:E->D) c6`; `u0:D`; `r0:D`; `s0:D`; `t0:D`]
   EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!H. H subgroup_of
        ec_group (L:D ring,(ph:E->D) c1,ph c2,ph c3,ph c4,ph c6) /\
        H HAS_SIZE N
        ==> ec_jinv
             (ec_velu (L,(w:B->D) a1,w a2,w a3,w a4,w a6)
               (IMAGE (ec_cov_point L (u0,r0,s0,t0)) H)) =
            I (ec_jinv (ec_velu (L,ph c1,ph c2,ph c3,ph c4,ph c6) H))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[I_THM] THEN
    MP_TAC(ISPECL
     [`L:D ring`; `(ph:E->D) c1`; `(ph:E->D) c2`; `(ph:E->D) c3`;
      `(ph:E->D) c4`; `(ph:E->D) c6`; `u0:D`; `r0:D`; `s0:D`; `t0:D`;
      `H:(D#D)option->bool`; `N:num`] VELU_JINV_COV_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN {z | z IN ring_carrier L /\
                   ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L}
         ==> (I:D->D) x IN
             {z | z IN ring_carrier L /\
                  ring_zpoly2 L c m (w jv) z = ring_0 L}) /\
    (!x y. x IN {z | z IN ring_carrier L /\
                     ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L} /\
           y IN {z | z IN ring_carrier L /\
                     ring_zpoly2 L c m (w jv) z = ring_0 L} /\
           (I:D->D) x = I y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL [SIMP_TAC[I_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:D ring`; `L:D ring`; `(ph:E->D) c1`; `(ph:E->D) c2`; `(ph:E->D) c3`;
    `(ph:E->D) c4`; `(ph:E->D) c6`; `(w:B->D) a1`; `(w:B->D) a2`;
    `(w:B->D) a3`; `(w:B->D) a4`; `(w:B->D) a6`; `N:num`;
    `ec_cov_point (L:D ring) (u0,r0,s0,t0)`; `I:D->D`;
    `{z | z IN ring_carrier L /\
          ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L}`;
    `{z | z IN ring_carrier L /\
          ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L}`]
   EC_CYCLIC_SUBGROUPS_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in3") (LABEL_TAC "inj3")) THEN
  SUBGOAL_THEN
   `FINITE {z | z IN ring_carrier L /\
                ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L} /\
    CARD {z | z IN ring_carrier L /\
              ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L} =
    dedekind_psi N`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM HAS_SIZE] THEN MATCH_MP_TAC CYCLIC_ROOTS_HAS_SIZE THEN
    MAP_EVERY EXISTS_TAC [`k0:A ring`; `(w:B->D) o (i1:A->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {H | H subgroup_of
                  ec_group (L:D ring,(w:B->D) a1,w a2,w a3,w a4,w a6) /\
                cyclic_group
                 (subgroup_generated
                   (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                H HAS_SIZE N} /\
    CARD {H | H subgroup_of
                ec_group (L:D ring,(w:B->D) a1,w a2,w a3,w a4,w a6) /\
              cyclic_group
               (subgroup_generated
                 (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
              H HAS_SIZE N} =
    dedekind_psi N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_FINITE_CYCLIC_SUBGROUPS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "in3" MP_TAC THEN REWRITE_TAC[IN_ELIM_THM];
    USE_THEN "inj3" ACCEPT_TAC;
    MP_TAC(ISPECL
     [`{H | H subgroup_of
              ec_group (L:D ring,(w:B->D) a1,w a2,w a3,w a4,w a6) /\
            cyclic_group
             (subgroup_generated
               (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
            H HAS_SIZE N}`;
      `{z | z IN ring_carrier L /\
            ring_zpoly2 (L:D ring) c m (w (jv:B)) z = ring_0 L}`;
      `\H. ec_jinv
            (ec_velu
              (L:D ring,(w:B->D) a1,w a2,w a3,w a4,w a6) H)`]
     SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "in3" MP_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "inj3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* The curve over an algebraically closed field L over kf: the invariant of  *)
(* the quotient is a bijection of the cyclic subgroups of N elements onto    *)
(* the roots in L of the polynomial of the data at the invariant of the      *)
(* curve (CYCLIC_ROOTS_MODEL and CYCLIC_ROOTS_TRANSPORT).                    *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_ALGEBRAICALLY_CLOSED = prove
 (`!(k0:A ring) N (c:num->num->int) m (kf:B ring) (L:D ring)
    i1 w a1 a2 a3 a4 a6.
        field k0 /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ring_irreducible
         (poly_ring (fraction_ring (poly_ring k0 (:1))) (:1))
         (\v:1->num.
             ring_fractionate (poly_ring k0 (:1))
               {y | ring_regular (poly_ring k0 (:1)) y}
               (\u:1->num. ring_of_int k0 (c (v one) (u one)))) /\
        field kf /\ algebraically_closed_field L /\
        ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,L) w /\
        ~(ring_of_num kf N = ring_0 kf) /\
        a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
        a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
        a6 IN ring_carrier kf /\
        ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
        transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6))
        ==> (!H. H subgroup_of ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                 cyclic_group
                  (subgroup_generated
                    (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                 H HAS_SIZE N
                 ==> ec_jinv (ec_velu (L,w a1,w a2,w a3,w a4,w a6) H)
                     IN ring_carrier L /\
                     ring_zpoly2 L c m (w (ec_jinv (kf,a1,a2,a3,a4,a6)))
                      (ec_jinv
                        (ec_velu
                          (L,w a1,w a2,w a3,w a4,w a6) H)) = ring_0 L) /\
            (!H H'. H subgroup_of ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                    H HAS_SIZE N /\
                    H' subgroup_of ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H') /\
                    H' HAS_SIZE N /\
                    ec_jinv
                     (ec_velu
                       (L,w a1,w a2,w a3,w a4,w a6) H) =
                    ec_jinv
                     (ec_velu
                       (L,w a1,w a2,w a3,w a4,w a6) H')
                    ==> H = H') /\
            (!y. y IN ring_carrier L /\
                 ring_zpoly2 L c m (w (ec_jinv (kf,a1,a2,a3,a4,a6))) y =
                 ring_0 L
                 ==> ?H. (H subgroup_of
                            ec_group (L,w a1,w a2,w a3,w a4,w a6) /\
                          cyclic_group
                           (subgroup_generated
                             (ec_group (L,w a1,w a2,w a3,w a4,w a6)) H) /\
                          H HAS_SIZE N) /\
                         ec_jinv
                          (ec_velu
                            (L,w a1,w a2,w a3,w a4,w a6) H) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num (k0:A ring) N = ring_0 k0)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `i1:A->B`) THEN
    ASM_REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    CYCLIC_ROOTS_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl ->
    let lv = cyclic_roots_goal_var "l" gl
    and gv = cyclic_roots_goal_var "G" gl in
    MATCH_MP_TAC(ISPECL
     [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`; lv; gv;
      mk_comb(gv,
       `ring_fractionate (poly_ring (k0:A ring) (:1))
         {y | ring_regular (poly_ring k0 (:1)) y} (poly_var k0 one)`);
      `kf:B ring`; `L:D ring`; `i1:A->B`; `w:B->D`; `a1:B`; `a2:B`; `a3:B`;
      `a4:B`; `a6:B`] CYCLIC_ROOTS_TRANSPORT)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE DESCENT TO A FIELD WITH THE N-TORSION.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If a Weierstrass curve with discriminant not 0 has N^2 points killed by   *)
(* N over a field om, then over an algebraically closed field L over om (N   *)
(* not divisible by the characteristic) every point killed by N is the       *)
(* image of a point over om (EC_TORSION_CARD: there are N^2 of them over     *)
(* L).                                                                       *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_MAP_SURJECTIVE = prove
 (`!(om:A ring) (L:B ring) i3 b1 b2 b3 b4 b6 N.
        field om /\ algebraically_closed_field L /\
        ring_monomorphism (om,L) i3 /\
        b1 IN ring_carrier om /\ b2 IN ring_carrier om /\
        b3 IN ring_carrier om /\ b4 IN ring_carrier om /\
        b6 IN ring_carrier om /\
        ~(ec_disc (om,b1,b2,b3,b4,b6) = ring_0 om) /\
        ~(ring_char L divides N) /\
        FINITE {P | P IN ec_points (om,b1,b2,b3,b4,b6) /\
                    group_pow (ec_group (om,b1,b2,b3,b4,b6)) P N = NONE} /\
        CARD {P | P IN ec_points (om,b1,b2,b3,b4,b6) /\
                  group_pow (ec_group (om,b1,b2,b3,b4,b6)) P N = NONE} =
        N EXP 2
        ==> !y. y IN group_carrier
                      (ec_group (L,i3 b1,i3 b2,i3 b3,i3 b4,i3 b6)) /\
                group_pow (ec_group (L,i3 b1,i3 b2,i3 b3,i3 b4,i3 b6)) y N =
                group_id (ec_group (L,i3 b1,i3 b2,i3 b3,i3 b4,i3 b6))
                ==> ?x. x IN group_carrier (ec_group (om,b1,b2,b3,b4,b6)) /\
                        ec_map i3 x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(i3:A->B) b1 IN ring_carrier L /\ i3 b2 IN ring_carrier L /\
    i3 b3 IN ring_carrier L /\ i3 b4 IN ring_carrier L /\
    i3 b6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `om:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (L:B ring,(i3:A->B) b1,i3 b2,i3 b3,i3 b4,i3 b6) = ring_0 L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om:A ring`; `L:B ring`; `i3:A->B`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
      `b6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (om:A ring,b1,b2,b3,b4,b6),
      ec_group (L:B ring,(i3:A->B) b1,i3 b2,i3 b3,i3 b4,i3 b6))
     (ec_map i3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`om:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `(i3:A->B) b1`; `(i3:A->B) b2`; `(i3:A->B) b3`;
    `(i3:A->B) b4`; `(i3:A->B) b6`] EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `tso = {P | P IN ec_points (om:A ring,b1,b2,b3,b4,b6) /\
              group_pow (ec_group (om,b1,b2,b3,b4,b6)) P N = NONE}` THEN
  MP_TAC(ISPECL
   [`L:B ring`; `(i3:A->B) b1`; `(i3:A->B) b2`; `(i3:A->B) b3`;
    `(i3:A->B) b4`; `(i3:A->B) b6`; `N:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tsl = {p | ec_curve (L:B ring,(i3:A->B) b1,i3 b2,i3 b3,i3 b4,i3 b6) p /\
              group_pow (ec_group (L,i3 b1,i3 b2,i3 b3,i3 b4,i3 b6)) p N =
              NONE}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN tsl <=>
        ec_curve (L:B ring,(i3:A->B) b1,i3 b2,i3 b3,i3 b4,i3 b6) y /\
        group_pow (ec_group (L,i3 b1,i3 b2,i3 b3,i3 b4,i3 b6)) y N = NONE`
  (LABEL_TAC "tslmem") THENL
   [EXPAND_TAC "tsl" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (i3:A->B)) tso = (tsl:(B#B)option->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["tso"; "tsl"] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `P:(A#A)option` THEN REWRITE_TAC[IN] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `om:A ring` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`P:(A#A)option`; `N:num`]
         (MATCH_MP GROUP_HOMOMORPHISM_POW (ASSUME
           `group_homomorphism
             (ec_group (om:A ring,b1,b2,b3,b4,b6),
              ec_group (L:B ring,(i3:A->B) b1,i3 b2,i3 b3,i3 b4,i3 b6))
             (ec_map i3)`))) THEN
        ASM_REWRITE_TAC[IN; ec_map] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[SYM th])];
      MP_TAC(ISPECL [`ec_map (i3:A->B)`; `tso:(A#A)option->bool`]
        CARD_IMAGE_INJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "tso" THEN
        REWRITE_TAC[IN_ELIM_THM; IN] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC EC_MAP_MONOMORPHISM_INJECTIVE THEN
        MAP_EVERY EXISTS_TAC
         [`om:A ring`; `L:B ring`; `i3:A->B`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
          `b6:A`] THEN
        ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `y:(B#B)option` THEN REWRITE_TAC[IN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:(B#B)option) IN tsl` MP_TAC THENL
   [USE_THEN "tslmem" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  UNDISCH_THEN `IMAGE (ec_map (i3:A->B)) tso = (tsl:(B#B)option->bool)`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXPAND_TAC "tso" THEN
  REWRITE_TAC[IN_ELIM_THM; IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:(A#A)option` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two pairs of maps of the coordinates whose composites agree on a ring r   *)
(* have composite point maps that agree on the points of a curve over r.     *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_COMMUTING_SQUARE = prove
 (`!(f:B->D) (g:A->B) (f':C->D) (g':A->C) r a1 a2 a3 a4 a6 P.
        (!x. x IN ring_carrier r ==> f (g x) = f' (g' x)) /\
        ec_curve (r,a1,a2,a3,a4,a6) P
        ==> ec_map f (ec_map g P) = ec_map f' (ec_map g' P)`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The invariant lies in om: let om be a field over kf and L an algebraic    *)
(* closure of om by i3. For a set hs of points of the curve over om, if the  *)
(* invariant of the cyclic quotient of the curve over L by the image of hs   *)
(* is a root of the polynomial of the data at the invariant j of the curve,  *)
(* then it is the image of an element of om. (It is fixed by the             *)
(* automorphisms of L over om, which fix the points of hs, and it is         *)
(* separable over om as a root of a polynomial that is separable over Fr:    *)
(* SEPARABLE_ELEMENT_ROOT_OF_SEPARABLE_POLY, SEPARABLE_ELEMENT_LARGER_BASE,  *)
(* SEPARABLE_ELEMENT_FIXED_IN_BASE.)                                         *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_RATIONAL = prove
 (`!(k0:A ring) N (c:num->num->int) m (kf:B ring) (om:C ring) (L:D ring)
    i1 i2 i3 a1 a2 a3 a4 a6 hs.
        field k0 /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        field kf /\ field om /\
        ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,om) i2 /\
        algebraic_extension (om,L) i3 /\ algebraically_closed_field L /\
        a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
        a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
        a6 IN ring_carrier kf /\
        transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
        hs SUBSET
        group_carrier (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
        ec_jinv
         (ec_velu
           (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),i3 (i2 a6))
           (IMAGE (ec_map i3) hs)) IN ring_carrier L /\
        ring_zpoly2 L c m (i3 (i2 (ec_jinv (kf,a1,a2,a3,a4,a6))))
         (ec_jinv
           (ec_velu
             (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),i3 (i2 a6))
             (IMAGE (ec_map i3) hs))) = ring_0 L
        ==> ?y. y IN ring_carrier om /\
                i3 y =
                ec_jinv
                 (ec_velu
                   (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),i3 (i2 a6))
                   (IMAGE (ec_map i3) hs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `ring_homomorphism (om:C ring,L:D ring) i3 /\
    ring_monomorphism (kf:B ring,om) i2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  ABBREV_TAC `jv = ec_jinv (kf:B ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC
   `yq = ec_jinv
          (ec_velu
            (L:D ring,(i3:C->D) ((i2:B->C) a1),i3 (i2 a2),i3 (i2 a3),
             i3 (i2 a4),i3 (i2 a6)) (IMAGE (ec_map i3) hs))` THEN
  SUBGOAL_THEN `(jv:B) IN ring_carrier kf` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k0:A ring,kf:B ring) i1 jv` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om /\ i2 (jv:B) IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`; `jv:B`]
    RATFUNC_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `gk:(((1->num)->A)#((1->num)->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring (poly_ring (k0:A ring) (:1)),L:D ring)
     ((i3:C->D) o (i2:B->C) o
      (gk:(((1->num)->A)#((1->num)->A)->bool)->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `om:C ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `kf:B ring` THEN
    ASM_REWRITE_TAC[field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    CYCLIC_ROOTS_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `L:D ring`;
    `(i3:C->D) o (i2:B->C) o
     (gk:(((1->num)->A)#((1->num)->A)->bool)->B)`;
    `(i3:C->D) o (i2:B->C) o (i1:A->B)`; `(i3:C->D) ((i2:B->C) jv)`;
    `c:num->num->int`; `m:num`; `yq:D`] CYCLIC_ROOTS_POLY_EVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `om:C ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `kf:B ring` THEN
      ASM_REWRITE_TAC[];
      CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[poly_eval; poly_evaluate] THEN
  ABBREV_TAC
   `P = \v:1->num.
           ring_fractionate (poly_ring (k0:A ring) (:1))
             {y | ring_regular (poly_ring k0 (:1)) y}
             (\u:1->num. ring_of_int k0 (c (v one) (u one)))` THEN
  ABBREV_TAC
   `gL = (i3:C->D) o (i2:B->C) o
         (gk:(((1->num)->A)#((1->num)->A)->bool)->B)` THEN
  MP_TAC(ISPECL
   [`fraction_ring (poly_ring (k0:A ring) (:1))`; `L:D ring`; `L:D ring`;
    `gL:(((1->num)->A)#((1->num)->A)->bool)->D`; `I:D->D`; `\v:1. (yq:D)`;
    `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
   POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_O_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gL:(((1->num)->A)#((1->num)->A)->bool)->D`;
    `fraction_ring (poly_ring (k0:A ring) (:1))`; `L:D ring`;
    `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`; `yq:D`]
   SEPARABLE_ELEMENT_ROOT_OF_SEPARABLE_POLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`gL:(((1->num)->A)#((1->num)->A)->bool)->D`; `I:D->D`; `i3:C->D`;
    `fraction_ring (poly_ring (k0:A ring) (:1))`; `L:D ring`; `om:C ring`;
    `L:D ring`; `yq:D`] SEPARABLE_ELEMENT_LARGER_BASE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_I; I_O_ID; I_THM] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "gL" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; o_THM] THEN
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC
     `(i2:B->C) ((gk:(((1->num)->A)#((1->num)->A)->bool)->B) x)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `kf:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN hs
        ==> ec_curve (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) P`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:(C#C)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    UNDISCH_TAC
     `hs SUBSET
      group_carrier
       (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))` THEN
    MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `Q:(C#C)option`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (i3:C->D)) hs SUBSET
    group_carrier
     (ec_group
       (L:D ring,i3 ((i2:B->C) a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
        i3 (i2 a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om:C ring`; `L:D ring`; `i3:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
     EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `field_extension (om:C ring,L:D ring) i3` THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    UNDISCH_TAC
     `hs SUBSET
      group_carrier
       (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier (galois_group (om:C ring,L:D ring) i3)
        ==> f (yq:D) = yq`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:D->D` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:D ring`; `f:D->D`; `(i3:C->D) ((i2:B->C) a1)`;
      `(i3:C->D) ((i2:B->C) a2)`; `(i3:C->D) ((i2:B->C) a3)`;
      `(i3:C->D) ((i2:B->C) a4)`; `(i3:C->D) ((i2:B->C) a6)`]
     EC_MAP_AUTOMORPHISM_FIXING_CURVE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (ec_map (i3:C->D)) hs` o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "yq" THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `Q:(C#C)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL
     [`f:D->D`; `i3:C->D`; `i3:C->D`; `I:C->C`; `om:C ring`;
      `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`; `(i2:B->C) a4`;
      `(i2:B->C) a6`; `Q:(C#C)option`] EC_MAP_COMMUTING_SQUARE) THEN
    ASM_SIMP_TAC[I_THM; EC_MAP_IDENTITY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i3:C->D`; `om:C ring`; `L:D ring`; `yq:D`]
    SEPARABLE_ELEMENT_FIXED_IN_BASE) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The descent: om a field over kf over which the curve has N^2 points       *)
(* killed by N, L an algebraic closure of om by i3. There is a map th from   *)
(* the cyclic subgroups of N elements of the curve over om to om with        *)
(* i3 (th hs) the invariant of the quotient of the curve over L by the       *)
(* image of hs; it is a bijection onto the roots in om of the polynomial of  *)
(* the data at the invariant of the curve, and th (sg hs) = sg (th hs) for   *)
(* the automorphisms sg of om over kf.                                       *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_DESCENT = prove
 (`!(k0:A ring) N (c:num->num->int) m (kf:B ring) (om:C ring) (L:D ring)
    i1 i2 i3 a1 a2 a3 a4 a6.
        field k0 /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ring_irreducible
         (poly_ring (fraction_ring (poly_ring k0 (:1))) (:1))
         (\v:1->num.
             ring_fractionate (poly_ring k0 (:1))
               {y | ring_regular (poly_ring k0 (:1)) y}
               (\u:1->num. ring_of_int k0 (c (v one) (u one)))) /\
        field kf /\ field om /\
        ring_homomorphism (k0,kf) i1 /\ ring_homomorphism (kf,om) i2 /\
        algebraic_extension (om,L) i3 /\ algebraically_closed_field L /\
        ~(ring_of_num kf N = ring_0 kf) /\
        a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
        a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
        a6 IN ring_carrier kf /\
        ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
        transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
        FINITE {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                    group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                              P N = NONE} /\
        CARD {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                  group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                            P N = NONE} = N EXP 2
        ==> ?th.
              (!hs. hs subgroup_of
                      ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                    hs HAS_SIZE N
                    ==> th hs IN ring_carrier om /\
                        i3 (th hs) =
                        ec_jinv
                         (ec_velu
                           (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
                            i3 (i2 a6)) (IMAGE (ec_map i3) hs))) /\
              (!hs. hs subgroup_of
                      ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                    hs HAS_SIZE N
                    ==> ring_zpoly2 om c m
                         (i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) (th hs) =
                        ring_0 om) /\
              (!hs hs'.
                    hs subgroup_of
                      ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                    hs HAS_SIZE N /\
                    hs' subgroup_of
                      ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs') /\
                    hs' HAS_SIZE N /\
                    th hs = th hs'
                    ==> hs = hs') /\
              (!y. y IN ring_carrier om /\
                   ring_zpoly2 om c m
                    (i2 (ec_jinv (kf,a1,a2,a3,a4,a6))) y = ring_0 om
                   ==> ?hs. (hs subgroup_of
                               ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                             cyclic_group
                              (subgroup_generated
                                (ec_group
                                  (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                             hs HAS_SIZE N) /\
                            th hs = y) /\
              (!sg hs.
                    sg IN group_carrier (galois_group (kf,om) i2) /\
                    hs subgroup_of
                      ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                    cyclic_group
                     (subgroup_generated
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                    hs HAS_SIZE N
                    ==> th (IMAGE (ec_map sg) hs) = sg (th hs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `ring_homomorphism (om:C ring,L:D ring) i3 /\
    ring_monomorphism (om,L) i3 /\
    ring_monomorphism (kf:B ring,om) i2 /\
    ring_monomorphism (k0:A ring,kf) i1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `field_extension (om:C ring,L:D ring) i3` THEN
      SIMP_TAC[field_extension];
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k0:A ring) N = ring_0 k0)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `i1:A->B`) THEN
    ASM_REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (kf:B ring,L:D ring) ((i3:C->D) o (i2:B->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `om:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`; `kf:B ring`;
    `L:D ring`; `i1:A->B`; `(i3:C->D) o (i2:B->C)`; `a1:B`; `a2:B`; `a3:B`;
    `a4:B`; `a6:B`] CYCLIC_ROOTS_ALGEBRAICALLY_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "c1" (el 0 l) THEN LABEL_TAC "c2" (el 1 l) THEN
    LABEL_TAC "c3" (el 2 l)) THEN
  ABBREV_TAC `jv = ec_jinv (kf:B ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `(jv:B) IN ring_carrier kf` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k0:A ring,kf:B ring) i1 jv` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om /\ i2 (jv:B) IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) = ring_0 om)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
      `a6:B`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (L:D ring) divides N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`om:C ring`; `L:D ring`; `i3:C->D`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    MP_TAC(ISPECL [`kf:B ring`; `om:C ring`; `i2:B->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      REWRITE_TAC[SYM th2; SYM th1])) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6),
      ec_group
       (L:D ring,(i3:C->D) (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
        i3 (i2 a6)))
     (ec_map i3)`
  (LABEL_TAC "hom3") THENL
   [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM_ALL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN group_carrier
                (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
          q IN group_carrier (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
          ec_map (i3:C->D) p = ec_map i3 q
          ==> p = q`
  (LABEL_TAC "inj3") THENL
   [MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`om:C ring`; `L:D ring`; `i3:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`; `p:(C#C)option`;
      `q:(C#C)option`] EC_MAP_MONOMORPHISM_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`om:C ring`; `L:D ring`; `i3:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
    `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`; `N:num`]
   EC_TORSION_MAP_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tors") THEN
  SUBGOAL_THEN
   `!hs. hs subgroup_of
           ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
         cyclic_group
          (subgroup_generated
            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
         hs HAS_SIZE N
         ==> IMAGE (ec_map (i3:C->D)) hs subgroup_of
             ec_group
              (L:D ring,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
               i3 (i2 a6)) /\
             cyclic_group
              (subgroup_generated
                (ec_group
                  (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
                   i3 (i2 a6)))
                (IMAGE (ec_map i3) hs)) /\
             IMAGE (ec_map i3) hs HAS_SIZE N`
  (LABEL_TAC "up") THENL
   [X_GEN_TAC `hs:(C#C)option->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!H. H subgroup_of
          ec_group
           (L:D ring,(i3:C->D) ((i2:B->C) a1),i3 (i2 a2),i3 (i2 a3),
            i3 (i2 a4),i3 (i2 a6)) /\
        cyclic_group
         (subgroup_generated
           (ec_group
             (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),i3 (i2 a6)))
           H) /\
        H HAS_SIZE N
        ==> ?hs. hs subgroup_of
                   ec_group (om:C ring,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                 cyclic_group
                  (subgroup_generated
                    (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
                 hs HAS_SIZE N /\
                 IMAGE (ec_map i3) hs = H`
  (LABEL_TAC "down") THENL
   [X_GEN_TAC `H:(D#D)option->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_TORSION_PREIMAGE THEN
    EXISTS_TAC
     `ec_group
       (L:D ring,(i3:C->D) ((i2:B->C) a1),i3 (i2 a2),i3 (i2 a3),
        i3 (i2 a4),i3 (i2 a6))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!hs. hs subgroup_of
           ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
         cyclic_group
          (subgroup_generated
            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
         hs HAS_SIZE N
         ==> ec_jinv
              (ec_velu
                (L:D ring,(i3:C->D) (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
                 i3 (i2 a6)) (IMAGE (ec_map i3) hs)) IN ring_carrier L /\
             ring_zpoly2 L c m (i3 (i2 (jv:B)))
              (ec_jinv
                (ec_velu
                  (L,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),i3 (i2 a6))
                  (IMAGE (ec_map i3) hs))) = ring_0 L`
  (LABEL_TAC "c1up") THENL
   [X_GEN_TAC `hs:(C#C)option->bool` THEN DISCH_TAC THEN
    USE_THEN "c1" MATCH_MP_TAC THEN USE_THEN "up" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!hs. hs subgroup_of
           ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
         cyclic_group
          (subgroup_generated
            (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) hs) /\
         hs HAS_SIZE N
         ==> ?y. y IN ring_carrier om /\
                 (i3:C->D) y =
                 ec_jinv
                  (ec_velu
                    (L:D ring,i3 (i2 a1),i3 (i2 a2),i3 (i2 a3),i3 (i2 a4),
                     i3 (i2 a6)) (IMAGE (ec_map i3) hs))`
  (LABEL_TAC "rat") THENL
   [X_GEN_TAC `hs:(C#C)option->bool` THEN DISCH_TAC THEN
    USE_THEN "c1up" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC CYCLIC_ROOTS_RATIONAL THEN
    MAP_EVERY EXISTS_TAC
     [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`; `kf:B ring`;
      `i1:A->B`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rat" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `th:((C#C)option->bool)->C`
   (LABEL_TAC "thdef")) THEN
  EXISTS_TAC `th:((C#C)option->bool)->C` THEN
  CONJ_TAC THENL [USE_THEN "thdef" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `hs:(C#C)option->bool` THEN DISCH_TAC THEN
    USE_THEN "thdef" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "c1up" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `i3:C->D`)) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`om:C ring`; `L:D ring`; `i3:C->D`;
      `ring_zpoly2 (om:C ring) c m ((i2:B->C) jv)
        (th (hs:(C#C)option->bool))`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_ZPOLY2] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`om:C ring`; `L:D ring`; `i3:C->D`; `c:num->num->int`; `m:num`;
      `(i2:B->C) jv`; `(th:((C#C)option->bool)->C) hs`]
     RING_ZPOLY2_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`hs:(C#C)option->bool`; `hs':(C#C)option->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "thdef" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    USE_THEN "thdef" (MP_TAC o SPEC `hs':(C#C)option->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun e2 -> DISCH_THEN(fun e1 ->
      ASSUME_TAC(TRANS (SYM e1) e2))) THEN
    USE_THEN "up" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "up" (MP_TAC o SPEC `hs':(C#C)option->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "c2" (MP_TAC o SPECL
     [`IMAGE (ec_map (i3:C->D)) hs`; `IMAGE (ec_map (i3:C->D)) hs'`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`ec_map (i3:C->D)`;
      `group_carrier
        (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))`]
     INJECTIVE_ON_IMAGE) THEN
    USE_THEN "inj3" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    USE_THEN "c3" (MP_TAC o SPEC `(i3:C->D) y`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`om:C ring`; `L:D ring`; `i3:C->D`; `c:num->num->int`; `m:num`;
          `(i2:B->C) jv`; `y:C`] RING_ZPOLY2_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `H:(D#D)option->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jH"))) THEN
    USE_THEN "down" (MP_TAC o SPEC `H:(D#D)option->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `hs:(C#C)option->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `hs:(C#C)option->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "thdef" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    UNDISCH_TAC `ring_monomorphism (om:C ring,L:D ring) i3` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`sg:C->C`; `hs:(C#C)option->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_automorphism (om:C ring) sg /\
    (!x. x IN ring_carrier kf ==> sg ((i2:B->C) x) = i2 x)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:C->C) IN group_carrier (galois_group (kf:B ring,om:C ring) i2)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (om:C ring,om) sg /\ ring_homomorphism (om,om) sg`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (om:C ring) sg` THEN
    REWRITE_TAC[ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:C->C) ((i2:B->C) a1) = i2 a1 /\ sg (i2 a2) = i2 a2 /\
    sg (i2 a3) = i2 a3 /\ sg (i2 a4) = i2 a4 /\ sg (i2 a6) = i2 a6`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6),
      ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
     (ec_map (sg:C->C))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om:C ring`; `om:C ring`; `sg:C->C`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
     EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN group_carrier
                (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
          q IN group_carrier (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
          ec_map (sg:C->C) p = ec_map sg q
          ==> p = q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`om:C ring`; `om:C ring`; `sg:C->C`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`; `p:(C#C)option`;
      `q:(C#C)option`] EC_MAP_MONOMORPHISM_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (sg:C->C)) hs subgroup_of
    ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
    cyclic_group
     (subgroup_generated
       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
       (IMAGE (ec_map sg) hs)) /\
    IMAGE (ec_map sg) hs HAS_SIZE N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN hs
        ==> ec_curve (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) P`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:(C#C)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    SUBGOAL_THEN
     `hs SUBSET
      group_carrier
       (ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6))`
    MP_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `Q:(C#C)option`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`i2:B->C`; `i3:C->D`; `kf:B ring`; `om:C ring`; `L:D ring`; `sg:C->C`]
   GALOIS_GROUP_EXTEND_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sgl:D->D` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[IN_GALOIS_GROUP; o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(i3:C->D) ((i2:B->C) a1) IN ring_carrier L /\
    i3 (i2 a2) IN ring_carrier L /\ i3 (i2 a3) IN ring_carrier L /\
    i3 (i2 a4) IN ring_carrier L /\ i3 (i2 a6) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sgl:D->D) ((i3:C->D) ((i2:B->C) a1)) = i3 (i2 a1) /\
    sgl (i3 (i2 a2)) = i3 (i2 a2) /\ sgl (i3 (i2 a3)) = i3 (i2 a3) /\
    sgl (i3 (i2 a4)) = i3 (i2 a4) /\ sgl (i3 (i2 a6)) = i3 (i2 a6)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:D ring`; `sgl:D->D`; `(i3:C->D) ((i2:B->C) a1)`;
    `(i3:C->D) ((i2:B->C) a2)`; `(i3:C->D) ((i2:B->C) a3)`;
    `(i3:C->D) ((i2:B->C) a4)`; `(i3:C->D) ((i2:B->C) a6)`]
   EC_MAP_AUTOMORPHISM_FIXING_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (ec_map (i3:C->D)) hs` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    USE_THEN "up" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (i3:C->D)) (IMAGE (ec_map (sg:C->C)) hs) =
    IMAGE (ec_map (sgl:D->D)) (IMAGE (ec_map i3) hs)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `Q:(C#C)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC EC_MAP_COMMUTING_SQUARE THEN
    MAP_EVERY EXISTS_TAC
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "thdef" (MP_TAC o SPEC `IMAGE (ec_map (sg:C->C)) hs`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "thdef" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))] THEN
  SUBGOAL_THEN
   `(sg:C->C) (th (hs:(C#C)option->bool)) IN ring_carrier om /\
    (sgl:D->D) ((i3:C->D) (th hs)) = i3 (sg (th hs))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `om:C ring` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_monomorphism (om:C ring,L:D ring) i3` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;


the_interface := mg_cyclic_roots_transfer_saved_interface;;
type_invention_error := mg_cyclic_roots_transfer_saved_tie;;
