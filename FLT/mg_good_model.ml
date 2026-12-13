(* ========================================================================= *)
(* The field of level N modulo +-1 of the curve with j-invariant t over an   *)
(* algebraically closed field k, and the orders of the zeros of t - j0 on    *)
(* it.                                                                       *)
(*                                                                           *)
(* Let l be algebraically closed and algebraic over k(t), t transcendental   *)
(* over k, N not divisible by the characteristic, E = ec_ofj t. Inside l     *)
(* there are a finite Galois extension Om of k(t) over which E has its N^2   *)
(* points of order dividing N, and the fixed field L in Om of the elements   *)
(* of Gal(Om/k(t)) that act on these points as +1 or as -1. L is finite and  *)
(* Galois over k(t), and for EVERY elliptic curve E0 over k and every zero   *)
(* w of t - j(E0) on L                                                       *)
(*                                                                           *)
(*      2 * ord_w(t - j(E0))  divides  CARD(ec_aut E0)                       *)
(*                                                                           *)
(* (EXISTS_GALOIS_LEVEL_FIELD_ORD_DIVIDES_CARD_EC_AUT): the ramification of  *)
(* the field of level N over the j-line is bounded by the automorphisms of   *)
(* the curve below, in every characteristic prime to N. So the zero orders   *)
(* of t divide 12 in characteristic 2 and 6 in characteristic 3, where       *)
(* j = 0 = 1728 has 24 and 12 automorphisms.                                 *)
(*                                                                           *)
(* Proof. At a zero W0 of t - j0 on Om the equivariant torsion reduction     *)
(* (EXISTS_EQUIVARIANT_TORSION_REDUCTION_OFJ_FORALL_PLACE_REDUCEHOM) gives   *)
(* a reduction theta of the points, injective on the torsion prime to the    *)
(* characteristic, and an antihomomorphism rho of the decomposition group D  *)
(* of W0 into ec_aut E0, equivariant, with trivial kernel and onto up to     *)
(* sign. The order of the zero w of L under W0 is the number of the          *)
(* restrictions to L of the elements of D (CURVE_GALOIS_COVER_PLACES), and   *)
(* two elements of D restrict alike iff they differ by an element acting as  *)
(* +-1 on the torsion; these are the elements whose rho acts as +-1 on the   *)
(* reduced torsion. The counting lemma                                       *)
(* CARD_IMAGE_MUL_CARD_DIVIDES_OF_ANTIMONOMORPHISM then gives that the       *)
(* order times the number of the automorphisms acting as +-1 divides         *)
(* CARD(ec_aut E0), and that number is even: -1 is not 1 (EC_AUT_ID_NEG).    *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   SIGNED_ACTION_SUBGROUP, SIGNED_ACTION_NORMAL_SUBGROUP   the elements    *)
(*       of a group that act on a set as the identity or as a given          *)
(*       involution form a subgroup, normal when the set is stable;          *)
(*   GALOIS_GROUP_IMAGE_STABILIZER_SUBGROUP   the elements of a Galois       *)
(*       group that map a set onto itself;                                   *)
(*   EC_MAP_RING_AUTOMORPHISM_TORSION   a field automorphism that fixes      *)
(*       the coefficients of a curve acts on its points by a group           *)
(*       endomorphism preserving the torsion;                                *)
(*   CURVE_GALOIS_SUBFIELD_ORD_EQ_CARD_RESTRICTIONS   the order of a zero    *)
(*       of t - j0 on an intermediate field of a Galois cover of the line    *)
(*       as the number of restrictions of the decomposition group;           *)
(*   EC_TORSION_REDUCTION_RESTRICTIONS_DIVIDES   the count at one place,     *)
(*       from the data of the torsion reduction there, and the main          *)
(*       theorem.                                                            *)
(* ========================================================================= *)

let mg_good_model_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ecofjplacered.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_good_grpindex.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := true;;

let mg_good_model_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The elements of a group that act on a set ts as the identity or as an     *)
(* involution ng of ts form a subgroup (for an action in either order of     *)
(* composition), and a normal subgroup when the action preserves ts and      *)
(* commutes with ng.                                                         *)
(* ------------------------------------------------------------------------- *)

let SIGNED_ACTION_SUBGROUP = prove
 (`!G (act:A->X->X) (ng:X->X) ts.
        (!p. p IN ts ==> act (group_id G) p = p) /\
        ((!x y p. x IN group_carrier G /\ y IN group_carrier G /\ p IN ts
                  ==> act (group_mul G x y) p = act x (act y p)) \/
         (!x y p. x IN group_carrier G /\ y IN group_carrier G /\ p IN ts
                  ==> act (group_mul G x y) p = act y (act x p))) /\
        (!p. p IN ts ==> ng p IN ts /\ ng (ng p) = p)
        ==> {x | x IN group_carrier G /\
                 ((!p. p IN ts ==> act x p = p) \/
                  (!p. p IN ts ==> act x p = ng p))} subgroup_of G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  (CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
   CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_ID]; ALL_TAC] THEN
   CONJ_TAC THENL
    [X_GEN_TAC `x:A` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sx")) THEN
     CONJ_TAC THENL [ASM_SMT_TAC[GROUP_INV]; ALL_TAC] THEN
     SUBGOAL_THEN
      `!p:X. p IN ts ==> act (group_inv G (x:A)) (act x p) = p`
     ASSUME_TAC THENL
      [ASM_SMT_TAC[GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_INV];
       ALL_TAC] THEN
     REMOVE_THEN "sx" DISJ_CASES_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
     X_GEN_TAC `p:X` THEN DISCH_TAC THEN ASM_SMT_TAC[];
     MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
     DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sx"))
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sy"))) THEN
     CONJ_TAC THENL [ASM_SMT_TAC[GROUP_MUL]; ALL_TAC] THEN
     SUBGOAL_THEN
      `!p:X. p IN ts
             ==> act (group_mul G (x:A) y) p = act x (act y p) \/
                 act (group_mul G x y) p = act y (act x p)`
     ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
     REMOVE_THEN "sx" DISJ_CASES_TAC THEN
     REMOVE_THEN "sy" DISJ_CASES_TAC THENL
      [DISJ1_TAC; DISJ2_TAC; DISJ2_TAC; DISJ1_TAC] THEN
     X_GEN_TAC `p:X` THEN DISCH_TAC THEN ASM_SMT_TAC[]]));;

let SIGNED_ACTION_NORMAL_SUBGROUP = prove
 (`!G (act:A->X->X) (ng:X->X) ts.
        (!p. p IN ts ==> act (group_id G) p = p) /\
        (!x y p. x IN group_carrier G /\ y IN group_carrier G /\ p IN ts
                 ==> act (group_mul G x y) p = act x (act y p)) /\
        (!x p. x IN group_carrier G /\ p IN ts ==> act x p IN ts) /\
        (!p. p IN ts ==> ng p IN ts /\ ng (ng p) = p) /\
        (!x p. x IN group_carrier G /\ p IN ts
               ==> act x (ng p) = ng (act x p))
        ==> {x | x IN group_carrier G /\
                 ((!p. p IN ts ==> act x p = p) \/
                  (!p. p IN ts ==> act x p = ng p))} normal_subgroup_of G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SIGNED_ACTION_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; group_conjugation] THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sx")) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:X. p IN ts
          ==> act (group_inv G (a:A)) p IN ts /\
              act (group_mul G a (group_mul G x (group_inv G a))) p =
              act a (act x (act (group_inv G a) p)) /\
              act a (act (group_inv G a) p) = p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_inv G (a:A) IN group_carrier G /\
      group_mul G x (group_inv G a) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  REMOVE_THEN "sx" DISJ_CASES_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
  X_GEN_TAC `p:X` THEN DISCH_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a Galois group that map a set onto itself form a          *)
(* subgroup (the decomposition group of a place); a field automorphism       *)
(* that fixes the coefficients of a curve acts on its points by a group      *)
(* endomorphism that preserves the torsion.                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_IMAGE_STABILIZER_SUBGROUP = prove
 (`!(h:A->B) k l w.
        {s | s IN group_carrier(galois_group(k,l) h) /\ IMAGE s w = w}
        subgroup_of galois_group(k,l) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; IMAGE_I; IMAGE_o] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `s:B->B` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  SET_TAC[]);;

let EC_MAP_RING_AUTOMORPHISM_TORSION = prove
 (`!f (sg:A->A) a1 a2 a3 a4 a6.
        field f /\ ring_automorphism f sg /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        sg a1 = a1 /\ sg a2 = a2 /\ sg a3 = a3 /\ sg a4 = a4 /\ sg a6 = a6
        ==> group_homomorphism
             (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
             (ec_map sg) /\
            !n p. p IN ec_tors(f,a1,a2,a3,a4,a6) n
                  ==> ec_map sg p IN ec_tors(f,a1,a2,a3,a4,a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `sg:A->A`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]);;

(* ------------------------------------------------------------------------- *)
(* A Galois cover m of the t-line over an algebraically closed field and     *)
(* an intermediate field e. Every zero w of t - j0 on e lies under a         *)
(* zero W0 on m, and its order is the number of the restrictions to e of     *)
(* the elements of the decomposition group of W0.                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_GALOIS_SUBFIELD_ORD_EQ_CARD_RESTRICTIONS = prove
 (`!k m (hm:A->C) t j0 e w.
        algebraically_closed_field k /\ field_extension (k,m) hm /\
        t IN ring_carrier m /\ j0 IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        e subfield_of m /\
        (t INSERT IMAGE hm (ring_carrier k)) SUBSET e /\
        curve_place (k,subfield_generated m e) hm w /\
        &0 < curve_ord (subfield_generated m e) w (ring_sub m t (hm j0))
        ==> ?W0. curve_place (k,m) hm W0 /\
                 &0 < curve_ord m W0 (ring_sub m t (hm j0)) /\
                 {y | y IN e /\ y IN W0} = w /\
                 curve_ord (subfield_generated m e) w
                   (ring_sub m t (hm j0)) =
                 &(CARD (IMAGE (RESTRICTION e)
                          {s | s IN group_carrier
                                 (galois_group
                                   (subfield_generated m
                                     (t INSERT IMAGE hm (ring_carrier k)),m)
                                   I) /\
                               IMAGE s W0 = W0}))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated m (e:C->bool)) = e /\
    ring_sub (subfield_generated m e) = ring_sub m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 RING_SUB_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C) IN e /\ (!c. c IN ring_carrier k ==> (hm:A->C) c IN e)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (kt:C ring) SUBSET e` ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `L = subfield_generated m (e:C->bool)` THEN
  SUBGOAL_THEN `field_extension (k:A ring,L:C ring) hm` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (L:C ring,m:C ring) I /\ field_extension (L,m) I /\
    ring_homomorphism (L,m) (I:C->C)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `kt:C ring`; `m:C ring`; `e:C->bool`]
      FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    MESON_TAC[FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `m:C ring`; `hm:A->C`; `I:C->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT_EXISTS) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:C->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `W0:C->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `m:C ring`; `hm:A->C`; `hm:A->C`;
                 `t:C`; `t:C`; `j0:A`; `I:C->C`; `W0:C->bool`]
    CURVE_GALOIS_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `&0 < curve_ord m W0 (ring_sub m t ((hm:A->C) j0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_binary "int_mul" (rand(concl th)))) THEN
    MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `m:C ring`; `hm:A->C`; `hm:A->C`;
                 `t:C`; `t:C`; `j0:A`; `I:C->C`; `W0:C->bool`]
    CURVE_GALOIS_COVER_PLACES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `f:C->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `m:C ring`; `hm:A->C`; `hm:A->C`;
                   `t:C`; `t:C`; `f:C->C`] CURVE_GALOIS_EMBEDDING_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c4") (MP_TAC o SPEC `I:C->C`)) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:C->C` THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; ring_homomorphism_extensions] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    REMOVE_THEN "c4" (MP_TAC o SPECL [`I:C->C`; `f:C->C`]) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:C->C` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `e:C->bool` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C->C`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`m:C ring`; `t INSERT IMAGE (hm:A->C) (ring_carrier k)`;
                 `s:C->C`] IN_GALOIS_GROUP_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (L:C ring,m:C ring) s` ASSUME_TAC THENL
   [SUBGOAL_THEN `(s:C->C) = s o (I:C->C)` SUBST1_TAC THENL
     [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `m:C ring` THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `s:C->C` THEN
    ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RESTRICTION];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `w:C->bool`)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:C` THEN
    ASM_CASES_TAC `(y:C) IN e` THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC PERMUTES_IMAGE_STABLE_IN THEN
    EXISTS_TAC `ring_carrier m:C->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The count at one place. om is a finite extension of kt, w a set (a place  *)
(* of om), e a subset of om whose pointwise stabilizer in Gal(om/kt) is a    *)
(* subgroup hh containing every element that acts as +1 or as -1 on the      *)
(* N-torsion of a curve over om with coefficients fixed by the group. With   *)
(* the data of the torsion reduction at w to a curve over k (theta, rho) as  *)
(* hypotheses: twice the number of the restrictions to e of the stabilizer   *)
(* of w divides the number of automorphisms of the curve over k.             *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_REDUCTION_RESTRICTIONS_DIVIDES =
 let grp1 = GROUP_RULE
  `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> group_mul G (group_mul G x (group_inv G y)) y = x`
 and grp2 = GROUP_RULE
  `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> (group_mul G x (group_inv G y) = group_id G <=> x = y)`
 and arith2 = prove
  (`!r a n:num. 2 divides a /\ (r * a) divides n ==> (2 * r) divides n`,
   REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
   DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:num` ASSUME_TAC)
     (X_CHOOSE_THEN `u:num` SUBST1_TAC)) THEN
   ASM_REWRITE_TAC[] THEN EXISTS_TAC `q * u:num` THEN
   REWRITE_TAC[MULT_AC]) in
 prove
 (`!(k:A ring) (om:B ring) (kt:B ring) c1 c2 c3 c4 c6 a1 a2 a3 a4 a6 N
    (w:B->bool) (e:B->bool) (hh:(B->B)->bool)
    (theta:(B#B)option->(A#A)option) (rho:(B->B)->A#A#A#A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     field om /\
     c1 IN ring_carrier om /\ c2 IN ring_carrier om /\
     c3 IN ring_carrier om /\ c4 IN ring_carrier om /\
     c6 IN ring_carrier om /\
     ~(ec_disc(om,c1,c2,c3,c4,c6) = ring_0 om) /\
     ~(ring_char k divides N) /\
     finite_extension (kt,om) I /\
     (!sg. sg IN group_carrier(galois_group (kt,om) I)
           ==> sg c1 = c1 /\ sg c2 = c2 /\ sg c3 = c3 /\ sg c4 = c4 /\
               sg c6 = c6) /\
     hh subgroup_of galois_group (kt,om) I /\
     (!sg z. sg IN hh /\ z IN e ==> sg z = z) /\
     (!sg. sg IN group_carrier(galois_group (kt,om) I) /\
           (!z. z IN e ==> sg z = z)
           ==> sg IN hh) /\
     (!sg. sg IN group_carrier(galois_group (kt,om) I) /\
           ((!P. P IN ec_tors (om,c1,c2,c3,c4,c6) N ==> ec_map sg P = P) \/
            (!P. P IN ec_tors (om,c1,c2,c3,c4,c6) N
                 ==> ec_map sg P =
                     group_inv (ec_group (om,c1,c2,c3,c4,c6)) P))
           ==> sg IN hh) /\
     group_homomorphism
      (ec_group(om,c1,c2,c3,c4,c6),ec_group(k,a1,a2,a3,a4,a6)) theta /\
     (!n P. ~(ring_char k divides n) /\
            P IN ec_tors (om,c1,c2,c3,c4,c6) n /\ theta P = NONE
            ==> P = NONE) /\
     (!sg. sg IN {sg | sg IN group_carrier(galois_group (kt,om) I) /\
                       IMAGE sg w = w}
           ==> rho sg IN ec_aut(k,a1,a2,a3,a4,a6)) /\
     (!sg sg'.
         sg IN {sg | sg IN group_carrier(galois_group (kt,om) I) /\
                     IMAGE sg w = w} /\
         sg' IN {sg | sg IN group_carrier(galois_group (kt,om) I) /\
                      IMAGE sg w = w}
         ==> rho(group_mul (galois_group (kt,om) I) sg sg') =
             ec_cov_mul k (rho sg') (rho sg)) /\
     (!sg P. sg IN {sg | sg IN group_carrier(galois_group (kt,om) I) /\
                         IMAGE sg w = w} /\
             P IN ec_points(om,c1,c2,c3,c4,c6)
             ==> ec_cov_point k (rho sg) (theta P) = theta(ec_map sg P)) /\
     (!c. c IN ec_aut(k,a1,a2,a3,a4,a6)
          ==> ?sg. sg IN {sg | sg IN group_carrier
                                      (galois_group (kt,om) I) /\
                                IMAGE sg w = w} /\
                   ((!P. P IN ec_points(om,c1,c2,c3,c4,c6)
                         ==> ec_cov_point k c (theta P) =
                             theta(ec_map sg P)) \/
                    (!P. P IN ec_points(om,c1,c2,c3,c4,c6)
                         ==> ec_cov_point k c (theta P) =
                             group_inv(ec_group(k,a1,a2,a3,a4,a6))
                              (theta(ec_map sg P))))) /\
     (!sg. sg IN {sg | sg IN group_carrier(galois_group (kt,om) I) /\
                       IMAGE sg w = w} /\
           rho sg = (ring_1 k,ring_0 k,ring_0 k,ring_0 k)
           ==> sg = I)
     ==> (2 * CARD(IMAGE (RESTRICTION e)
                    {sg | sg IN group_carrier(galois_group (kt,om) I) /\
                          IMAGE sg w = w}))
         divides CARD(ec_aut(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 16 ths)) THEN
    MAP_EVERY (fun (n,th) ->
       LABEL_TAC n (if mem n ["e1"; "inj"; "r7"]
                    then MATCH_MP (TAUT `p ==> ~ ~p`) th else th))
     (zip ["fix"; "hsub"; "e1"; "e2"; "hin"; "hom"; "inj";
           "r3"; "r4"; "r5"; "r6"; "r7"]
          (snd(chop_list 16 ths)))) THEN
  ABBREV_TAC
   `dec = {sg | sg IN group_carrier(galois_group (kt:B ring,om:B ring) I) /\
                IMAGE sg (w:B->bool) = w}` THEN
  SUBGOAL_THEN
   `dec subgroup_of galois_group (kt:B ring,om:B ring) I /\
    (!sg. sg IN dec ==> sg IN group_carrier(galois_group (kt,om) I)) /\
    FINITE(dec:(B->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dec" THEN
    REWRITE_TAC[GALOIS_GROUP_IMAGE_STABILIZER_SUBGROUP] THEN
    SIMP_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group (kt:B ring,om:B ring) I)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`om:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FINITE_EC_AUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_ID_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "hom" (MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2
   (LABEL_TAC "h2") (CONJUNCTS_THEN2 (LABEL_TAC "h3") (LABEL_TAC "h4")))) THEN
  MP_TAC(ISPECL [`om:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                 `N:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [subgroup_of] THEN ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "t2") (LABEL_TAC "t3")))) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(galois_group (kt:B ring,om:B ring) I)
         ==> sg permutes ring_carrier om /\
             group_homomorphism
              (ec_group(om,c1,c2,c3,c4,c6),ec_group(om,c1,c2,c3,c4,c6))
              (ec_map sg) /\
             (!P. P IN ec_tors (om,c1,c2,c3,c4,c6) N
                  ==> ec_map sg P IN ec_tors (om,c1,c2,c3,c4,c6) N)`
  (LABEL_TAC "act") THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fix" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`om:B ring`; `sg:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
                   `c6:B`] EC_MAP_RING_AUTOMORPHISM_TORSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ec_aut(k:A ring,a1,a2,a3,a4,a6)
        ==> c IN ec_covs k /\
            group_homomorphism
             (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,a1,a2,a3,a4,a6))
             (ec_cov_point k c)`
  (LABEL_TAC "ahom") THENL
   [X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[IN_EC_AUT_GEN];
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `c:A#A#A#A`] EC_AUT_POINTS) THEN
      ASM_REWRITE_TAC[group_automorphism] THEN
      REWRITE_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c q. c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
          q IN ec_points(k,a1,a2,a3,a4,a6)
          ==> ec_cov_point k c q IN ec_points(k,a1,a2,a3,a4,a6) /\
              ec_cov_point k c (group_inv (ec_group(k,a1,a2,a3,a4,a6)) q) =
              group_inv (ec_group(k,a1,a2,a3,a4,a6)) (ec_cov_point k c q)`
  (LABEL_TAC "aut1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "ahom" (MP_TAC o SPEC `c:A#A#A#A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c q. c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
          q IN ec_points(k,a1,a2,a3,a4,a6)
          ==> ec_cov_inv k c IN ec_aut(k,a1,a2,a3,a4,a6) /\
              ec_cov_point k (ec_cov_inv k c) (ec_cov_point k c q) = q`
  (LABEL_TAC "aut2") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`; `c:A#A#A#A`]
      GROUP_INV) THEN
    MP_TAC(ISPECL [`ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`; `c:A#A#A#A`]
      GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`] EC_COV_POINT_ONE) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A#A#A#A`; `ec_cov_inv k (c:A#A#A#A)`;
                   `q:(A#A)option`] EC_COV_POINT_MUL) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. P IN ec_tors (om:B ring,c1,c2,c3,c4,c6) N /\
          Q IN ec_tors (om,c1,c2,c3,c4,c6) N /\
          (theta:(B#B)option->(A#A)option) P = theta Q
          ==> P = Q`
  (LABEL_TAC "inj2" o MATCH_MP (TAUT `p ==> ~ ~p`)) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(om:B ring,c1,c2,c3,c4,c6)`; `P:(B#B)option`;
                   `Q:(B#B)option`] grp2) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "inj" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
    EXISTS_TAC `N:num` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                   `(theta:(B#B)option->(A#A)option) Q`] GROUP_MUL_RINV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (let asg_tm =
    `{c | c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
          ((!p. p IN IMAGE (theta:(B#B)option->(A#A)option)
                           (ec_tors (om:B ring,c1,c2,c3,c4,c6) N)
                ==> ec_cov_point k c p = p) \/
           (!p. p IN IMAGE theta (ec_tors (om,c1,c2,c3,c4,c6) N)
                ==> ec_cov_point k c p =
                    group_inv (ec_group(k,a1,a2,a3,a4,a6)) p))}` in
   SUBGOAL_THEN
    (subst [asg_tm,`asg:(A#A#A#A)->bool`]
      `(asg:(A#A#A#A)->bool) subgroup_of
       ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`)
   ASSUME_TAC THENL
    [MP_TAC(ISPECL
      [`ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`;
       `ec_cov_point (k:A ring)`;
       `group_inv (ec_group(k:A ring,a1,a2,a3,a4,a6))`;
       `IMAGE (theta:(B#B)option->(A#A)option)
              (ec_tors (om:B ring,c1,c2,c3,c4,c6) N)`]
      SIGNED_ACTION_SUBGROUP) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
      [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
       MATCH_MP_TAC EC_COV_POINT_ONE THEN
       MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
       ASM_SIMP_TAC[];
       DISJ2_TAC THEN
       REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
       X_GEN_TAC `x:A#A#A#A` THEN DISCH_TAC THEN
       X_GEN_TAC `y:A#A#A#A` THEN DISCH_TAC THEN
       X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
       MATCH_MP_TAC EC_COV_POINT_MUL THEN
       MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
       ASM_SIMP_TAC[];
       X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN CONJ_TAC THENL
        [REWRITE_TAC[IN_IMAGE] THEN
         EXISTS_TAC `group_inv (ec_group(om:B ring,c1,c2,c3,c4,c6))
                               (P:(B#B)option)` THEN
         ASM_SIMP_TAC[];
         MATCH_MP_TAC GROUP_INV_INV THEN ASM_SIMP_TAC[]]];
     ALL_TAC] THEN
   ABBREV_TAC (mk_eq(`asg:(A#A#A#A)->bool`,asg_tm))) THEN
  SUBGOAL_THEN
   `!c. c IN asg <=>
        c IN ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
        ((!P. P IN ec_tors (om:B ring,c1,c2,c3,c4,c6) N
              ==> ec_cov_point k c
                    ((theta:(B#B)option->(A#A)option) P) = theta P) \/
         (!P. P IN ec_tors (om,c1,c2,c3,c4,c6) N
              ==> ec_cov_point k c (theta P) =
                  group_inv (ec_group(k,a1,a2,a3,a4,a6)) (theta P)))`
  (LABEL_TAC "ain") THENL
   [EXPAND_TAC "asg" THEN REWRITE_TAC[IN_ELIM_THM; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (kt:B ring,om:B ring) I`;
    `ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`;
    `dec:(B->B)->bool`;
    `(dec:(B->B)->bool) INTER hh`;
    `RESTRICTION (e:B->bool):(B->B)->(B->B)`;
    `rho:(B->B)->A#A#A#A`;
    `asg:(A#A#A#A)->bool`]
   CARD_IMAGE_MUL_CARD_DIVIDES_OF_ANTIMONOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTER_SUBSET];
      MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (galois_group (kt:B ring,om:B ring) I)
          (group_inv (galois_group (kt,om) I) x) y IN dec`
      MP_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_INTER; CONJUNCT2 GALOIS_GROUP] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "act" (MP_TAC o SPEC `x:B->B`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES o CONJUNCT1) THEN
      STRIP_TAC THEN EQ_TAC THEN DISCH_THEN(LABEL_TAC "eq") THENL
       [USE_THEN "e2" MATCH_MP_TAC THEN REWRITE_TAC[o_THM] THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        REMOVE_THEN "eq" (MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        USE_THEN "e1"
         (MP_TAC o SPECL [`inverse (x:B->B) o (y:B->B)`; `z:B`] o
          REWRITE_RULE[]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[o_THM] THEN
        DISCH_THEN(fun th ->
          GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN
      USE_THEN "r7" (ACCEPT_TAC o REWRITE_RULE[]);
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN
      USE_THEN "r6" (MP_TAC o SPEC `c:A#A#A#A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `sg:B->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgn"))) THEN
      SUBGOAL_THEN
       `(rho:(B->B)->A#A#A#A) sg IN ec_aut(k:A ring,a1,a2,a3,a4,a6)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ec_cov_mul k (c:A#A#A#A)
           (ec_cov_inv k ((rho:(B->B)->A#A#A#A) sg))`;
        `sg:B->B`] THEN
      MP_TAC(ISPECL [`ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`; `c:A#A#A#A`;
                     `(rho:(B->B)->A#A#A#A) sg`] grp1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ain" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `ec_cov_inv k ((rho:(B->B)->A#A#A#A) sg) IN
        ec_aut(k:A ring,a1,a2,a3,a4,a6) /\
        ec_cov_mul k c (ec_cov_inv k (rho sg)) IN ec_aut(k,a1,a2,a3,a4,a6)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`;
                       `(rho:(B->B)->A#A#A#A) sg`] GROUP_INV) THEN
        MP_TAC(ISPECL [`ec_aut_group(k:A ring,a1,a2,a3,a4,a6)`;
                       `c:A#A#A#A`;
                       `ec_cov_inv k ((rho:(B->B)->A#A#A#A) sg)`]
          GROUP_MUL) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!P. P IN ec_tors (om:B ring,c1,c2,c3,c4,c6) N
            ==> ec_cov_point k
                  (ec_cov_mul k c (ec_cov_inv k ((rho:(B->B)->A#A#A#A) sg)))
                  ((theta:(B#B)option->(A#A)option) P) =
                ec_cov_point k (ec_cov_inv k (rho sg))
                  (ec_cov_point k c (theta P)) /\
                ec_cov_point k (rho sg) (theta P) = theta (ec_map sg P) /\
                theta P IN ec_points(k:A ring,a1,a2,a3,a4,a6) /\
                P IN ec_points(om,c1,c2,c3,c4,c6)`
      (LABEL_TAC "key") THENL
       [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC EC_COV_POINT_MUL THEN
        MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      (let key_tac =
        X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
        REMOVE_THEN "key" (MP_TAC o SPEC `P:(B#B)option`) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
         (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
        REMOVE_THEN "sg1" (MP_TAC o SPEC `P:(B#B)option`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        DISCH_THEN(SUBST1_TAC o SYM) in
       let rsg = `(rho:(B->B)->A#A#A#A) sg`
       and thp = `(theta:(B#B)option->(A#A)option) P` in
       REMOVE_THEN "sgn" (DISJ_CASES_THEN (LABEL_TAC "sg1")) THENL
        [DISJ1_TAC THEN key_tac THEN
         USE_THEN "aut2" (MP_TAC o SPECL [rsg; thp]) THEN
         (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[];
         DISJ2_TAC THEN key_tac THEN
         USE_THEN "aut1" (MP_TAC o SPECL [rsg; thp]) THEN
         (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
         DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
         USE_THEN "aut1" (MP_TAC o SPECL
          [`ec_cov_inv k ((rho:(B->B)->A#A#A#A) sg)`;
           `ec_cov_point k ((rho:(B->B)->A#A#A#A) sg)
              ((theta:(B#B)option->(A#A)option) P)`]) THEN
         (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
         DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
         AP_TERM_TAC THEN
         USE_THEN "aut2" (MP_TAC o SPECL [rsg; thp]) THEN
         (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
         ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);
      X_GEN_TAC `sg:B->B` THEN
      USE_THEN "ain" (fun th -> REWRITE_TAC[th; IN_INTER]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sg1"))) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "hin" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "act" (MP_TAC o SPEC `sg:B->B`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(LABEL_TAC "stab" o CONJUNCT2 o CONJUNCT2) THEN
      REMOVE_THEN "sg1" (DISJ_CASES_THEN (LABEL_TAC "sg2")) THENL
       [DISJ1_TAC; DISJ2_TAC] THEN
      X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
      USE_THEN "inj2" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "r5" (MP_TAC o SPECL [`sg:B->B`; `P:(B#B)option`]) THEN
      (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "sg2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC arith2 THEN
  EXISTS_TAC `CARD(asg:(A#A#A#A)->bool)` THEN ASM_REWRITE_TAC[] THEN
  (let n1 = `(ring_neg k (ring_1 k):A,ring_0 k:A,
              ring_neg k (a1:A),ring_neg k (a3:A))`
   and gg = `ec_aut_group(k:A ring,a1,a2,a3,a4,a6)` in
   SUBGOAL_THEN
    (mk_conj(mk_comb(mk_comb(`(IN):A#A#A#A->(A#A#A#A->bool)->bool`,n1),
                     `asg:(A#A#A#A)->bool`),
             `FINITE(asg:(A#A#A#A)->bool)`))
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [USE_THEN "ain" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
       DISJ2_TAC THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
       MATCH_MP_TAC EC_COV_POINT_NEG_ONE THEN ASM_SIMP_TAC[];
       MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC `ec_aut(k:A ring,a1,a2,a3,a4,a6)` THEN
       ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]];
     ALL_TAC] THEN
   REMOVE_THEN "ain" (K ALL_TAC) THEN
   SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`ec_cov_mul (k:A ring)`,n1),n1),
                       `(ring_1 k:A,ring_0 k:A,ring_0 k:A,ring_0 k:A)`))
   ASSUME_TAC THENL
    [REWRITE_TAC[ec_cov_mul; PAIR_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC;
     ALL_TAC] THEN
   MP_TAC(ISPECL [mk_comb(mk_comb(`subgroup_generated:
                    (A#A#A#A)group->(A#A#A#A->bool)->(A#A#A#A)group`,gg),
                    `asg:(A#A#A#A)->bool`); n1]
     GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
   MP_TAC(ISPECL [gg; `asg:(A#A#A#A)->bool`]
     CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   ASM_REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
   MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
   MP_TAC(ISPECL [gg; n1] GROUP_ELEMENT_ORDER_EQ_2) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   MP_TAC(ISPECL [gg; n1] GROUP_POW_2) THEN
   ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The main theorem: the field of level N modulo +-1 of the curve with       *)
(* j-invariant t, inside an algebraically closed l algebraic over k(t), and  *)
(* the divisibility of the orders of the zeros of t - j(E0) on it.           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_GALOIS_LEVEL_FIELD_ORD_DIVIDES_CARD_EC_AUT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (N:num).
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension(k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(ring_of_num k N = ring_0 k)
        ==> ?s s'.
              s IN finite_galois_subfields
                    (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),
                     l) I /\
              FINITE {P | ec_curve(ec_ofj (subfield_generated l s) t) P /\
                          group_pow
                           (ec_group(ec_ofj (subfield_generated l s) t))
                           P N = NONE} /\
              CARD {P | ec_curve(ec_ofj (subfield_generated l s) t) P /\
                        group_pow(ec_group(ec_ofj (subfield_generated l s) t))
                         P N = NONE} = N EXP 2 /\
              s' IN finite_galois_subfields
                     (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),
                      l) I /\
              s' =
              fixed_field (subfield_generated l s)
               {sg | sg IN group_carrier
                            (galois_group
                              (subfield_generated l
                                (t INSERT IMAGE h (ring_carrier k)),
                               subfield_generated l s) I) /\
                     ((!P. P IN ec_tors (ec_ofj (subfield_generated l s) t) N
                           ==> ec_map sg P = P) \/
                      (!P. P IN ec_tors (ec_ofj (subfield_generated l s) t) N
                           ==> ec_map sg P =
                               group_inv
                                (ec_group (ec_ofj (subfield_generated l s) t))
                                P))} /\
              !a1 a2 a3 a4 a6 (w:B->bool).
                 a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
                 a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
                 a6 IN ring_carrier k /\
                 ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
                 curve_place (k,subfield_generated l s') h w /\
                 &0 < curve_ord (subfield_generated l s') w
                        (ring_sub l t (h (ec_jinv(k,a1,a2,a3,a4,a6))))
                 ==> (&2 * curve_ord (subfield_generated l s') w
                             (ring_sub l t (h (ec_jinv(k,a1,a2,a3,a4,a6)))))
                     divides &(CARD(ec_aut(k,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l) /\ ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_OVER_0];
      UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) (ring_of_num l 1728)` THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. ec_ofj (subfield_generated l u) (t:B) =
        (subfield_generated l u,SND(ec_ofj l t))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[ec_ofj; ec_ofj0; ec_ofj1728; ec_ofj_generic;
                SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_ofj l (t:B) =
    (l,ring_sub l t (ring_of_num l 1728),ring_0 l,ring_0 l,
     ring_mul l (ring_neg l (ring_of_num l 36))
                (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
     ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_OFJ_GENERIC] THEN REWRITE_TAC[ec_ofj_generic];
    ALL_TAC] THEN
  POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; SND])) THEN
  ABBREV_TAC `c1 = ring_sub l (t:B) (ring_of_num l 1728)` THEN
  ABBREV_TAC
   `c4 = ring_mul l (ring_neg l (ring_of_num l 36)) (ring_pow l (c1:B) 3)` THEN
  ABBREV_TAC `c6 = ring_neg l (ring_pow l (c1:B) 5)` THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "ring_homomorphism")) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`
  THEN
  SUBGOAL_THEN `field(kt:B ring)` ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier(kt:B ring) /\
    (!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier kt)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c1:B) IN ring_carrier kt /\ ring_0 l IN ring_carrier (kt:B ring) /\
    (c4:B) IN ring_carrier kt /\ (c6:B) IN ring_carrier kt`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c6"; "c4"; "c1"] THEN
    SUBGOAL_THEN
     `ring_0 l = ring_0 (kt:B ring) /\ ring_neg l = ring_neg kt /\
      ring_mul l = ring_mul kt /\ ring_sub l = ring_sub kt /\
      ring_pow l = ring_pow kt /\ ring_of_num (l:B ring) = ring_of_num kt`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "kt" THEN
      REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                  RING_POW_SUBFIELD_GENERATED;
                  RING_OF_NUM_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG;
                 RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides N)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`]
    EXISTS_EQUIVARIANT_TORSION_REDUCTION_OFJ_FORALL_PLACE_REDUCEHOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l (s:B->bool)) = s /\
    field(subfield_generated l (s:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier kt ==> x IN s` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN
    FIRST_ASSUM(MP_TAC o check (is_binary "SUBSET" o concl)) THEN
    REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l s)
      ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)) = kt`
  ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    ASM_SIMP_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c1:B) IN s /\ ring_0 l IN (s:B->bool) /\ (c4:B) IN s /\ (c6:B) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subfield_generated l (s:B->bool),c1:B,ring_0 l,ring_0 l,c4,c6) =
      ring_0 (subfield_generated l s))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `t:B`]
      EC_OFJ_DISC_UNIT) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(galois_group (kt:B ring,subfield_generated l s) I)
         ==> sg (c1:B) = c1 /\ sg (ring_0 l) = ring_0 l /\
             sg (ring_0 l) = ring_0 l /\ sg c4 = c4 /\ sg c6 = c6`
  (LABEL_TAC "fixc") THENL
   [X_GEN_TAC `sg:B->B` THEN REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(galois_group (kt:B ring,subfield_generated l s) I)
         ==> group_homomorphism
              (ec_group(subfield_generated l s,c1:B,ring_0 l,ring_0 l,c4,c6),
               ec_group(subfield_generated l s,c1,ring_0 l,ring_0 l,c4,c6))
              (ec_map sg) /\
             (!n p. p IN ec_tors
                          (subfield_generated l s,c1,ring_0 l,ring_0 l,c4,c6) n
                    ==> ec_map sg p IN
                        ec_tors
                         (subfield_generated l s,c1,ring_0 l,ring_0 l,c4,c6)
                         n)`
  (LABEL_TAC "gact") THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_MAP_RING_AUTOMORPHISM_TORSION THEN
    USE_THEN "fixc" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `c1:B`;
                 `ring_0 (l:B ring)`; `ring_0 (l:B ring)`; `c4:B`; `c6:B`;
                 `N:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ec_tors (subfield_generated l s,c1:B,ring_0 l,ring_0 l,c4,c6) N
        ==> p IN group_carrier
                  (ec_group
                    (subfield_generated l s,c1,ring_0 l,ring_0 l,c4,c6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (kt:B ring,subfield_generated l (s:B->bool)) I`;
    `ec_map:(B->B)->(B#B)option->(B#B)option`;
    `group_inv (ec_group(subfield_generated l (s:B->bool),c1:B,
                         ring_0 l,ring_0 l,c4:B,c6:B))`;
    `ec_tors (subfield_generated l (s:B->bool),c1:B,
              ring_0 l,ring_0 l,c4:B,c6:B) N`]
   SIGNED_ACTION_NORMAL_SUBGROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; EC_MAP_COMPOSE] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; I_THM];
      REPEAT STRIP_TAC THEN
      USE_THEN "gact" (MP_TAC o SPEC `x:B->B`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_INV_INV THEN ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN
      USE_THEN "gact" (MP_TAC o SPEC `x:B->B`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o CONJUNCT1) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  ABBREV_TAC
   `hh = {sg | sg IN group_carrier
                      (galois_group (kt:B ring,subfield_generated l s) I) /\
               ((!P. P IN ec_tors
                           (subfield_generated l s,c1:B,ring_0 l,ring_0 l,
                            c4,c6) N
                     ==> ec_map sg P = P) \/
                (!P. P IN ec_tors
                           (subfield_generated l s,c1,ring_0 l,ring_0 l,
                            c4,c6) N
                     ==> ec_map sg P =
                         group_inv
                          (ec_group(subfield_generated l s,c1,ring_0 l,
                                    ring_0 l,c4,c6)) P))}` THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                 (galois_group (kt:B ring,subfield_generated l s) I) /\
         ((!P. P IN ec_tors
                     (subfield_generated l s,c1:B,ring_0 l,ring_0 l,c4,c6) N
               ==> ec_map sg P = P) \/
          (!P. P IN ec_tors
                     (subfield_generated l s,c1,ring_0 l,ring_0 l,c4,c6) N
               ==> ec_map sg P =
                   group_inv
                    (ec_group(subfield_generated l s,c1,ring_0 l,ring_0 l,
                              c4,c6)) P))
         ==> sg IN hh`
  (LABEL_TAC "hin") THENL
   [EXPAND_TAC "hh" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `subfield_generated l (s:B->bool)`;
                 `hh:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e = fixed_field (subfield_generated l (s:B->bool)) hh` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!sg z:B. sg IN hh /\ z IN e ==> sg z = z`
  (LABEL_TAC "e1" o MATCH_MP (TAUT `p ==> ~ ~p`)) THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[IN_FIXED_FIELD] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                 (galois_group (kt:B ring,subfield_generated l s) I) /\
         (!z:B. z IN e ==> sg z = z)
         ==> sg IN hh`
  (LABEL_TAC "e2") THENL
   [X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(lhs(concl th)))) = "group_carrier"
       with Failure _ -> false))) THEN
    MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `e:B->bool`;
                   `sg:B->B`] IN_GALOIS_GROUP_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET s /\ e subfield_of l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [SUBFIELD_OF_SUBFIELD_GENERATED_EQ]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l s) (e:B->bool) =
    subfield_generated l e`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->bool) IN finite_galois_subfields (kt,l) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
    MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `subfield_generated l (s:B->bool)`;
                   `e:B->bool`] GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
    MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `subfield_generated l (s:B->bool)`;
                   `e:B->bool`] FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "red") THEN
  MAP_EVERY EXISTS_TAC [`s:B->bool`; `e:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `w:B->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC `j0 = ec_jinv(k:A ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN `(j0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "j0" THEN
    REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN s /\
    field_extension (k:A ring,subfield_generated l (s:B->bool)) h /\
    (t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET e /\
    hh subgroup_of galois_group (kt:B ring,subfield_generated l s) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      SUBGOAL_THEN `!x:B. x IN ring_carrier kt ==> x IN e` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM SUBSET] THEN
        FIRST_ASSUM(MP_TAC o check (fun th ->
          is_binary "SUBSET" (concl th) && rand(concl th) = `e:B->bool`)) THEN
        REWRITE_TAC[IMAGE_I];
        ASM_SIMP_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE]];
      MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (s:B->bool)`; `h:A->B`;
                 `t:B`; `j0:A`; `e:B->bool`; `w:B->bool`]
    CURVE_GALOIS_SUBFIELD_ORD_EQ_CARD_RESTRICTIONS) THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)))) THEN
  REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_divides] THEN
  REMOVE_THEN "red" (MP_TAC o SPECL
   [`j0:A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `W0:B->bool`;
    `{y:B | y IN W0 /\
            (y = ring_0 (subfield_generated l (s:B->bool)) \/
             ~(ring_inv (subfield_generated l s) y IN W0))}`]) THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subfield_generated l (s:B->bool)`; `h:A->B`;
      `W0:B->bool`;
      `{y:B | y IN W0 /\
              (y = ring_0 (subfield_generated l (s:B->bool)) \/
               ~(ring_inv (subfield_generated l s) y IN W0))}`]
     CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated l (s:B->bool)`; `kt:B ring`;
    `c1:B`; `ring_0 (l:B ring)`; `ring_0 (l:B ring)`; `c4:B`; `c6:B`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `N:num`;
    `W0:B->bool`; `e:B->bool`; `hh:(B->B)->bool`;
    `theta:(B#B)option->(A#A)option`; `rho:(B->B)->A#A#A#A`]
   EC_TORSION_REDUCTION_RESTRICTIONS_DIVIDES) THEN
  ANTS_TAC THENL
   [USE_THEN "e1" (fun th -> REWRITE_TAC[REWRITE_RULE[] th]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_good_model_saved_interface;;
type_invention_error := mg_good_model_saved_tie;;
