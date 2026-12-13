(* ========================================================================= *)
(* The two restrictions of a place of X_0(N l) to X_0(N), in every model.    *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0moduli_base.ml at the level N l, l        *)
(* a prime: k and L algebraically closed, h : k -> L, t in L transcendental  *)
(* over k, L algebraic over k(t), ps an embedding of the function field of   *)
(* X_0(N l) with ps j = t, and C a cyclic subgroup of order N l of the curve *)
(* ec_ofj L t such that ps (j(q^d)) is the invariant of the quotient by the  *)
(* subgroup of order d of C, for every d dividing N l. For a place y' of the *)
(* function field at which j is finite, and a curve E0 over k with the       *)
(* invariant j(y'), X0_MODEL_TOWER_PLACE_RESTRICTIONS gives a cyclic         *)
(* subgroup H of order N l of E0 (the reduction of C) such that: if Velu's   *)
(* quotient of E0 by the part G of order l of H is carried back to E0 by a   *)
(* change of variables that maps the image of H onto l H, then the           *)
(* restrictions of y' to the function field of X_0(N) along the inclusion    *)
(* and along the substitution q -> q^l are equal.                            *)
(*                                                                           *)
(* The proof. X0_MODEL_PLACE_GOOD_MODEL: a valuation ring v of L over the    *)
(* place, with residue field k, and a model of ec_ofj L t with good          *)
(* reduction at v whose reduction is E0 itself; H is the reduction of C.     *)
(* EC_GOOD_MODEL_VELU_STEP: Velu's quotient by the part of order l of the    *)
(* model is a good model, its reduction is Velu's quotient of E0 by G, the   *)
(* maps commute with reduction, and the invariants of the quotients in       *)
(* stages agree. X0_MODEL_QEXPAND_AUTOMORPHISM: the embeddings ps and        *)
(* ps o (q -> q^l) of the function field of X_0(N) differ by an              *)
(* automorphism sg of L (uniqueness of the algebraic closure). Under sg the  *)
(* curve ec_ofj L t goes to the curve of the invariant ps (j(q^l)), which is *)
(* Velu's quotient up to a change of variables, and l C goes to the image of *)
(* C (the invariant of the quotient determines the subgroup:                 *)
(* X0_MODEL_JINV_INJECTIVE). So the second restriction is cut out by the     *)
(* valuation ring sg^-1 v on the pair (ec_ofj L t, l C), and the theorem on  *)
(* the place of a reduced pair (X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE of     *)
(* FLT/mg_x0moduli_red.ml) gives the equality.                               *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* lines (between the needs lines the orders under which the files of the    *)
(* tree are read there); the interface is restored at the end.               *)
(* ========================================================================= *)

let mg_x0moduli_tower_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_conj.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0moduli_velured.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_resfield.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;

let mg_x0moduli_tower_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A finite cyclic subgroup has a generator whose order is the size of the   *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CYCLIC_SUBGROUP_HAS_GENERATOR = prove
 (`!(G:A group) c n.
        c subgroup_of G /\ cyclic_group (subgroup_generated G c) /\
        c HAS_SIZE n
        ==> ?x. x IN c /\ x IN group_carrier G /\
                group_element_order G x = n /\
                group_carrier (subgroup_generated G {x}) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cyclic_group]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:A` THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (subgroup_generated G (c:A->bool)) {x} =
    subgroup_generated G {x}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G {x:A}) = c`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(c:A->bool) HAS_SIZE n` THEN
  REWRITE_TAC[HAS_SIZE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In the cyclic subgroup generated by an element x of order n l, the        *)
(* elements killed by l are the multiples of n x, and the multiples by l of  *)
(* the elements are the multiples of l x; the image of a cyclic subgroup     *)
(* under a homomorphism is generated by the image of the generator.          *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_TORSION_PART_GENERATED = prove
 (`!(G:A group) x n l.
        x IN group_carrier G /\ group_element_order G x = n * l /\
        ~(n = 0) /\ ~(l = 0)
        ==> {y | y IN group_carrier (subgroup_generated G {x}) /\
                 group_pow G y l = group_id G} =
            group_carrier (subgroup_generated G {group_pow G x n})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (group_carrier (subgroup_generated G {x:A}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated G {group_pow G (x:A) n}) SUBSET
    group_carrier (subgroup_generated G {x})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    REWRITE_TAC[SING_SUBSET; SUBGROUP_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `1`; `n:num`]
      GROUP_POW_IN_SUBGROUP_GENERATED_POW) THEN
    ASM_SIMP_TAC[GROUP_POW_1; DIVIDES_1];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
  ASM_CASES_TAC `(y:A) IN group_carrier (subgroup_generated G {x})` THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `n:num`; `i:num`]
    GROUP_POW_IN_SUBGROUP_GENERATED_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_MUL; GROUP_POW_EQ_ID; DIVIDES_RMUL2_EQ]);;

let CYCLIC_SUBGROUP_POW_IMAGE_GENERATED = prove
 (`!(G:A group) x l.
        x IN group_carrier G
        ==> IMAGE (\y. group_pow G y l)
                  (group_carrier (subgroup_generated G {x})) =
            group_carrier (subgroup_generated G {group_pow G x l})`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; GROUP_POW] THEN
  REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `i:int` THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC INT_MUL_SYM);;

let CYCLIC_SUBGROUP_HOMOMORPHIC_IMAGE_GENERATED = prove
 (`!(G:A group) (G':B group) f x.
        group_homomorphism (G,G') f /\ x IN group_carrier G
        ==> IMAGE f (group_carrier (subgroup_generated G {x})) =
            group_carrier (subgroup_generated G' {f x})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `f:A->B`; `{x:A}`]
    SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let CYCLIC_SUBGROUP_POW_GENERATED = prove
 (`!(G:A group) x d n.
        x IN group_carrier G /\ group_element_order G x = d * n /\
        ~(d = 0) /\ ~(n = 0)
        ==> group_pow G x d IN group_carrier G /\
            group_element_order G (group_pow G x d) = n /\
            group_carrier (subgroup_generated G {group_pow G x d})
            subgroup_of G /\
            cyclic_group
             (subgroup_generated G
               (group_carrier (subgroup_generated G {group_pow G x d}))) /\
            group_carrier (subgroup_generated G {group_pow G x d})
            HAS_SIZE n /\
            group_carrier (subgroup_generated G {group_pow G x d}) SUBSET
            group_carrier (subgroup_generated G {x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_pow G (x:A) d IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (group_pow G (x:A) d) = n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `x:A`; `d:num`] GROUP_ELEMENT_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
                  SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
                  CYCLIC_GROUP_GENERATED] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `group_pow G (x:A) d`]
      FINITE_CYCLIC_SUBGROUP_ORDER) THEN
    MP_TAC(ISPECL [`G:A group`; `group_pow G (x:A) d`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    REWRITE_TAC[SING_SUBSET; SUBGROUP_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `1`; `d:num`]
      GROUP_POW_IN_SUBGROUP_GENERATED_POW) THEN
    ASM_SIMP_TAC[GROUP_POW_1; DIVIDES_1]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction at a valuation ring with residue isomorphism e is a             *)
(* homomorphism of the group of a good model into the group of the reduced   *)
(* curve; the discriminant of a curve does not change in a generated         *)
(* subfield.                                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODEL_REDUCTION_HOMOMORPHISM = prove
 (`!(k:A ring) (L:B ring) v m e b1 b2 b3 b4 b6.
        field k /\ valuation_subring L v /\
        maximal_ideal (subring_generated L v) m /\
        ring_isomorphism (quotient_ring (subring_generated L v) m,k) e /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated L v) (ec_disc (L,b1,b2,b3,b4,b6))
        ==> group_homomorphism
             (ec_group (L,b1,b2,b3,b4,b6),
              ec_group (k,e (ring_coset (subring_generated L v) m b1),
                          e (ring_coset (subring_generated L v) m b2),
                          e (ring_coset (subring_generated L v) m b3),
                          e (ring_coset (subring_generated L v) m b4),
                          e (ring_coset (subring_generated L v) m b6)))
             (\P. ec_map e (ec_vreduce L v m P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
    `b6:B`] EC_VREDUCE_VALUATION_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (L:B ring) v) m`; `k:A ring`;
    `e:(B->bool)->A`;
    `ring_coset (subring_generated (L:B ring) v) m b1`;
    `ring_coset (subring_generated (L:B ring) v) m b2`;
    `ring_coset (subring_generated (L:B ring) v) m b3`;
    `ring_coset (subring_generated (L:B ring) v) m b4`;
    `ring_coset (subring_generated (L:B ring) v) m b6`]
   EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN(fun th2 -> POP_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_COMPOSE (CONJ th1 th2)))) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC);;

let EC_DISC_SUBFIELD_GENERATED = prove
 (`!(r:A ring) s b1 b2 b3 b4 b6.
        ec_disc (subfield_generated r s,b1,b2,b3,b4,b6) =
        ec_disc (r,b1,b2,b3,b4,b6)`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
              CONJUNCT2 SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
              RING_POW_SUBFIELD_GENERATED;
              RING_OF_NUM_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The model at a place, over L: a valuation ring v of L that cuts out the   *)
(* place w of the function field, with residue field k, and a model of the   *)
(* curve ec_ofj L t with good reduction at v whose reduction is the given    *)
(* curve E0 itself; the reduction H of C is a cyclic subgroup of order M of  *)
(* E0 whose orbit under the automorphisms has the ramification index of the  *)
(* place over the j-line as its length.                                      *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_GOOD_MODEL = prove
 (`!(k:A ring) (L:B ring) h t M ps C w a1 a2 a3 a4 a6.
        algebraically_closed_field k /\ algebraically_closed_field L /\
        field_extension (k,L) h /\ transcendental_over (k,L) h t /\
        algebraic_extension
         (subfield_generated L (t INSERT IMAGE h (ring_carrier k)),L) I /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,L) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        C subgroup_of ec_group (ec_ofj L t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj L t)) C) /\
        C HAS_SIZE M /\
        (!sg. sg IN group_carrier
                     (galois_group
                       (subfield_generated L
                         (t INSERT IMAGE h (ring_carrier k)),L) I)
              ==> ((!x. x IN ring_carrier (x0_function_field k M)
                        ==> sg (ps x) = ps x) <=>
                   IMAGE (ec_map sg) C = C)) /\
        curve_place (k,x0_function_field k M) (laurent_const k) w /\
        modular_jq k IN w /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_jinv(k,a1,a2,a3,a4,a6) =
        curve_eval (k,x0_function_field k M) (laurent_const k) w
                   (modular_jq k)
        ==> ?v m e b1 b2 b3 b4 b6 kap H.
              valuation_subring L v /\
              maximal_ideal (subring_generated L v) m /\
              IMAGE h (ring_carrier k) SUBSET v /\
              {y | y IN ring_carrier (x0_function_field k M) /\
                   ps y IN v} = w /\
              ring_isomorphism
               (quotient_ring (subring_generated L v) m,k) e /\
              (!c. c IN ring_carrier k
                   ==> e (ring_coset (subring_generated L v) m (h c)) = c) /\
              b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
              kap IN ec_covs L /\
              ec_cov (ec_ofj L t) kap = (L,b1,b2,b3,b4,b6) /\
              ring_unit (subring_generated L v)
               (ec_disc (L,b1,b2,b3,b4,b6)) /\
              e (ring_coset (subring_generated L v) m b1) = a1 /\
              e (ring_coset (subring_generated L v) m b2) = a2 /\
              e (ring_coset (subring_generated L v) m b3) = a3 /\
              e (ring_coset (subring_generated L v) m b4) = a4 /\
              e (ring_coset (subring_generated L v) m b6) = a6 /\
              H = IMAGE
                   (\P. ec_map e
                         (ec_vreduce L v m (ec_cov_point L kap P))) C /\
              H subgroup_of ec_group (k,a1,a2,a3,a4,a6) /\
              cyclic_group
               (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
              H HAS_SIZE M /\
              place_ramification_j k M w *
              CARD {c | c IN ec_aut (k,a1,a2,a3,a4,a6) /\
                        IMAGE (ec_cov_point k c) H = H} =
              CARD (ec_aut (k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `C:(B#B)option->bool`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
   X0_MODEL_PLACE_REDUCED_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (let hd = fst(strip_comb(rhs(concl th))) in
     is_const hd && fst(dest_const hd) = "curve_eval"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `W:B->bool`
   (X_CHOOSE_THEN `mW:B->bool` MP_TAC))) THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`; `kappa:B#B#B#B`;
    `eW:(B->bool)->A`; `gma:A#A#A#A`; `H:(A#A)option->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "H")) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `s:B->bool`]
        X0_MODULI_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN
   `valuation_subring (subfield_generated (L:B ring) s) W /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN W)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place (k:A ring,subfield_generated (L:B ring) s) h W` THEN
    SIMP_TAC[curve_place];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:B ring) s`; `W:B->bool`; `mW:B->bool`]
   ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (subfield_generated (L:B ring) s,L) I /\
    ring_homomorphism (subfield_generated (L:B ring) s,L) I /\
    ring_homomorphism (k,L) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_SUBFIELD_INCLUSION] THEN
    SIMP_TAC[RING_MONOMORPHISM_SUBFIELD_INCLUSION;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    UNDISCH_TAC `field_extension (k:A ring,L:B ring) h` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated (L:B ring) s`; `L:B ring`; `W:B->bool`;
    `mW:B->bool`] VALUATION_SUBRING_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool` (X_CHOOSE_THEN `m:B->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN W ==> x IN s) /\ (!x:B. x IN mW ==> x IN W) /\
    (!x:B. x IN s ==> x IN ring_carrier L)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(W:B->bool) SUBSET s` THEN
    UNDISCH_TAC `(mW:B->bool) SUBSET W` THEN
    UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier L` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN W ==> x IN v) /\ (!x:B. x IN mW ==> x IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
     [SUBGOAL_THEN `(x:B) IN s` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      SUBGOAL_THEN `(x:B) IN s` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier (x0_function_field (k:A ring) M) /\
         (ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v} = w`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `{y | y IN ring_carrier (x0_function_field (k:A ring) M) /\
           (ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN W} = w` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC
     `(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier (x0_function_field (k:A ring) M)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `!x:B. x IN s ==> (x IN v <=> x IN W)` THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `IMAGE (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
       (ring_carrier (x0_function_field (k:A ring) M)) SUBSET s` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (L:B ring) s`; `W:B->bool`; `mW:B->bool`;
    `eW:(B->bool)->A`; `d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`]
   EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `ec_jinv (subfield_generated (L:B ring) s,d1,d2,d3,d4,d6) = t`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (L:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `kappa:B#B#B#B`] EC_COV_JINV_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (L:B ring) s`; `t:B`] EC_OFJ_JINV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(eW:(B->bool)->A)
      (ring_coset (subring_generated (subfield_generated L s) W) mW d1)`;
    `(eW:(B->bool)->A)
      (ring_coset (subring_generated (subfield_generated L s) W) mW d2)`;
    `(eW:(B->bool)->A)
      (ring_coset (subring_generated (subfield_generated L s) W) mW d3)`;
    `(eW:(B->bool)->A)
      (ring_coset (subring_generated (subfield_generated L s) W) mW d4)`;
    `(eW:(B->bool)->A)
      (ring_coset (subring_generated (subfield_generated L s) W) mW d6)`;
    `gma:A#A#A#A`] EC_COV_JINV_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (L:B ring) s`; `h:A->B`; `W:B->bool`;
    `mW:B->bool`; `eW:(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `v:B->bool`; `m:B->bool`;
    `ec_jinv (k:A ring,a1,a2,a3,a4,a6)`]
   X0_MODEL_VALUATION_RESIDUE_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC `!x:B. x IN mW ==> x IN m` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?u0 r0 s0 t0:B. (kappa:B#B#B#B) = (u0,r0,s0,t0)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((u0:B) IN s /\ ~(u0 = ring_0 L) /\ r0 IN s /\ s0 IN s /\ t0 IN s) /\
    (u0,r0,s0,t0) IN ec_covs (L:B ring)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(u0:B,r0:B,s0:B,t0:B) IN ec_covs (subfield_generated L s)` THEN
    ASM_REWRITE_TAC[IN_EC_COVS; CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov (L:B ring,c1,c2,c3,c4,c6) (u0,r0,s0,t0) = (L,d1,d2,d3,d4,d6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (L:B ring) s`; `L:B ring`; `I:B->B`;
      `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `u0:B`; `r0:B`; `s0:B`; `t0:B`;
      `d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`] WVF_COV_HOM) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d1:B) IN v /\ d2 IN v /\ d3 IN v /\ d4 IN v /\ d6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated L v) (ec_disc (L:B ring,d1,d2,d3,d4,d6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated (subfield_generated (L:B ring) s) W)
       (ec_disc (subfield_generated L s,d1,d2,d3,d4,d6))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; EC_DISC_SUBFIELD_GENERATED;
                 FIELD_UNIT] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated (L:B ring) s)
               (ec_disc (L,d1,d2,d3,d4,d6)) =
      ring_inv L (ec_disc (L,d1,d2,d3,d4,d6))`
    SUBST_ALL_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (L:B ring) s`; `L:B ring`; `h:A->B`;
    `h:A->B`; `I:B->B`; `W:B->bool`; `mW:B->bool`; `v:B->bool`; `m:B->bool`;
    `eW:(B->bool)->A`; `e:(B->bool)->A`] EC_VREDUCE_FIELD_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[I_THM; EC_MAP_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq1") (LABEL_TAC "eq2")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`; `d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`; `gma:A#A#A#A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_GOOD_MODEL_LIFT_COV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:B#B#B#B` MP_TAC) THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "lift" (last ths)) THEN
  SUBGOAL_THEN
   `ec_cov_mul (L:B ring) (u0,r0,s0,t0) w0 IN ec_covs L /\
    ec_cov (L:B ring,c1,c2,c3,c4,c6) (ec_cov_mul L (u0,r0,s0,t0) w0) =
    (L,b1,b2,b3,b4,b6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_COVS_MUL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
        `(u0:B,r0:B,s0:B,t0:B)`; `w0:B#B#B#B`] EC_COV_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN C
        ==> P IN ec_points (L:B ring,c1,c2,c3,c4,c6) /\
            P IN ec_points (subfield_generated L s,c1,c2,c3,c4,c6)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(C:(B#B)option->bool) subgroup_of ec_group (L,c1,c2,c3,c4,c6)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[EC_GROUP; SUBSET];
      UNDISCH_TAC
       `(C:(B#B)option->bool) SUBSET
        ec_tors (subfield_generated L s,c1,c2,c3,c4,c6) M` THEN
      REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `P:(B#B)option`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`subfield_generated (L:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
        `c6:B`; `P:(B#B)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular; CONJUNCT2 SUBFIELD_GENERATED] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[IN; th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE
     (\P. ec_map (e:(B->bool)->A)
           (ec_vreduce L v m
             (ec_cov_point (L:B ring) (ec_cov_mul L (u0,r0,s0,t0) w0) P)))
     C = H`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "H")) THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(P:(B#B)option) IN ec_points (L:B ring,c1,c2,c3,c4,c6) /\
      P IN ec_points (subfield_generated L s,c1,c2,c3,c4,c6)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `(u0:B,r0:B,s0:B,t0:B)`; `w0:B#B#B#B`; `P:(B#B)option`]
     EC_COV_POINT_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated (L:B ring) s`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`;
      `(u0:B,r0:B,s0:B,t0:B)`; `P:(B#B)option`] EC_COV_POINT_IN_POINTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated (L:B ring) s`; `L:B ring`; `I:B->B`;
      `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `u0:B`; `r0:B`; `s0:B`; `t0:B`; `P:(B#B)option`] EC_MAP_COV_POINT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[EC_MAP_ID; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    REMOVE_THEN "eq2" (MP_TAC o SPECL
     [`d1:B`; `d2:B`; `d3:B`; `d4:B`; `d6:B`;
      `ec_cov_point (L:B ring) (u0,r0,s0,t0) (P:(B#B)option)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "lift" MATCH_MP_TAC THEN
    MATCH_MP_TAC EC_COV_POINT_IN_POINTS THEN
    MAP_EVERY EXISTS_TAC [`c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`v:B->bool`; `m:B->bool`; `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`;
    `b4:B`; `b6:B`; `ec_cov_mul (L:B ring) (u0,r0,s0,t0) w0`;
    `H:(A#A)option->bool`] THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The Velu step in a good model. A curve (L,b) with good reduction          *)
(* (k,a) at v and a point Q of order N l, N l not in the maximal ideal:      *)
(* Velu's quotient (L,c) by the multiples of N Q is a good model, its        *)
(* reduction is Velu's quotient of (k,a) by the multiples of N (Red Q),      *)
(* Velu's maps commute with the reductions, the image of <Q> is a cyclic     *)
(* subgroup of order N of (L,c) (VELU_MAP_IMAGE_SUBGROUP), and Velu's        *)
(* quotient of (L,c) by it has the invariant of Velu's quotient of (L,b)     *)
(* by <Q> (VELU_COMPOSE_JINV).                                               *)
(* ------------------------------------------------------------------------- *)

let EC_GOOD_MODEL_VELU_STEP = prove
 (`!(k:A ring) (L:B ring) v m e b1 b2 b3 b4 b6 a1 a2 a3 a4 a6 Q N l.
        algebraically_closed_field k /\ algebraically_closed_field L /\
        valuation_subring L v /\
        maximal_ideal (subring_generated L v) m /\
        ring_isomorphism (quotient_ring (subring_generated L v) m,k) e /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        ring_unit (subring_generated L v) (ec_disc (L,b1,b2,b3,b4,b6)) /\
        e (ring_coset (subring_generated L v) m b1) = a1 /\
        e (ring_coset (subring_generated L v) m b2) = a2 /\
        e (ring_coset (subring_generated L v) m b3) = a3 /\
        e (ring_coset (subring_generated L v) m b4) = a4 /\
        e (ring_coset (subring_generated L v) m b6) = a6 /\
        Q IN ec_points (L,b1,b2,b3,b4,b6) /\
        group_element_order (ec_group (L,b1,b2,b3,b4,b6)) Q = N * l /\
        ~(ring_of_num L (N * l) IN m)
        ==> ?c1 c2 c3 c4 c6.
              (c1 IN v /\ c2 IN v /\ c3 IN v /\ c4 IN v /\ c6 IN v) /\
              ec_velu (L,b1,b2,b3,b4,b6)
               (group_carrier
                 (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                   {group_pow (ec_group (L,b1,b2,b3,b4,b6)) Q N})) =
              (L,c1,c2,c3,c4,c6) /\
              ring_unit (subring_generated L v)
               (ec_disc (L,c1,c2,c3,c4,c6)) /\
              group_element_order (ec_group (k,a1,a2,a3,a4,a6))
               (ec_map e (ec_vreduce L v m Q)) = N * l /\
              ec_velu (k,a1,a2,a3,a4,a6)
               (group_carrier
                 (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6))
                   {group_pow (ec_group (k,a1,a2,a3,a4,a6))
                     (ec_map e (ec_vreduce L v m Q)) N})) =
              (k,e (ring_coset (subring_generated L v) m c1),
                 e (ring_coset (subring_generated L v) m c2),
                 e (ring_coset (subring_generated L v) m c3),
                 e (ring_coset (subring_generated L v) m c4),
                 e (ring_coset (subring_generated L v) m c6)) /\
              (!P. P IN ec_points (L,b1,b2,b3,b4,b6)
                   ==> ec_map e
                        (ec_vreduce L v m
                          (ec_velu_map (L,b1,b2,b3,b4,b6)
                            (group_carrier
                              (subgroup_generated
                                (ec_group (L,b1,b2,b3,b4,b6))
                                {group_pow (ec_group (L,b1,b2,b3,b4,b6))
                                  Q N}))
                            P)) =
                       ec_velu_map (k,a1,a2,a3,a4,a6)
                        (group_carrier
                          (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6))
                            {group_pow (ec_group (k,a1,a2,a3,a4,a6))
                              (ec_map e (ec_vreduce L v m Q)) N}))
                        (ec_map e (ec_vreduce L v m P))) /\
              IMAGE
               (ec_velu_map (L,b1,b2,b3,b4,b6)
                 (group_carrier
                   (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                     {group_pow (ec_group (L,b1,b2,b3,b4,b6)) Q N})))
               (group_carrier
                 (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6)) {Q}))
              subgroup_of ec_group (L,c1,c2,c3,c4,c6) /\
              cyclic_group
               (subgroup_generated (ec_group (L,c1,c2,c3,c4,c6))
                 (IMAGE
                   (ec_velu_map (L,b1,b2,b3,b4,b6)
                     (group_carrier
                       (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                         {group_pow (ec_group (L,b1,b2,b3,b4,b6)) Q N})))
                   (group_carrier
                     (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                       {Q})))) /\
              IMAGE
               (ec_velu_map (L,b1,b2,b3,b4,b6)
                 (group_carrier
                   (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                     {group_pow (ec_group (L,b1,b2,b3,b4,b6)) Q N})))
               (group_carrier
                 (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6)) {Q}))
              HAS_SIZE N /\
              ec_jinv
               (ec_velu (L,c1,c2,c3,c4,c6)
                 (IMAGE
                   (ec_velu_map (L,b1,b2,b3,b4,b6)
                     (group_carrier
                       (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                         {group_pow (ec_group (L,b1,b2,b3,b4,b6)) Q N})))
                   (group_carrier
                     (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6))
                       {Q})))) =
              ec_jinv
               (ec_velu (L,b1,b2,b3,b4,b6)
                 (group_carrier
                   (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6)) {Q})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier L` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier L` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b1:B) IN ring_carrier L /\ b2 IN ring_carrier L /\
    b3 IN ring_carrier L /\ b4 IN ring_carrier L /\ b6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_num (L:B ring) n IN v` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated (L:B ring) v`; `n:num`] RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(l = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM MULT_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (L:B ring) (N * l) IN m)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (L:B ring) l IN m) /\ ~(ring_of_num (L:B ring) N IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (L:B ring) (N * l) IN m)` THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THENL
     [MP_TAC(ISPECL
       [`subring_generated (L:B ring) v`; `m:B->bool`;
        `ring_of_num (L:B ring) N`; `ring_of_num (L:B ring) l`]
       IN_RING_IDEAL_LMUL);
      MP_TAC(ISPECL
       [`subring_generated (L:B ring) v`; `m:B->bool`;
        `ring_of_num (L:B ring) N`; `ring_of_num (L:B ring) l`]
       IN_RING_IDEAL_RMUL)] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (L:B ring) l = ring_0 L) /\
    ~(ring_of_num (L:B ring) N = ring_0 L) /\
    ~(ring_of_num (L:B ring) (N * l) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(ring_of_num (L:B ring) l IN m)`;
      UNDISCH_TAC `~(ring_of_num (L:B ring) N IN m)`;
      UNDISCH_TAC `~(ring_of_num (L:B ring) (N * l) IN m)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc (L:B ring,b1,b2,b3,b4,b6) = ring_0 L)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated L v)
       (ec_disc (L:B ring,b1,b2,b3,b4,b6))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:(B#B)option) IN group_carrier (ec_group (L,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group (L:B ring,b1,b2,b3,b4,b6)`; `Q:(B#B)option`; `N:num`; `l:num`]
   CYCLIC_SUBGROUP_POW_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `group_pow (ec_group (L:B ring,b1,b2,b3,b4,b6)) Q N IN
    ec_points (L,b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_pow (ec_group (L:B ring,b1,b2,b3,b4,b6)) Q N IN
      group_carrier (ec_group (L,b1,b2,b3,b4,b6))` THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `Q:(B#B)option`; `N * l`]
   EC_VELU_CYCLIC_VREDUCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B`
   (X_CHOOSE_THEN `x3:B` (X_CHOOSE_THEN `x4:B` (X_CHOOSE_THEN `x6:B`
     (ASSUME_TAC o el 7 o CONJUNCTS)))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `group_pow (ec_group (L:B ring,b1,b2,b3,b4,b6)) Q N`; `l:num`]
   EC_VELU_CYCLIC_VREDUCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "red" (last ths)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
   EC_GOOD_MODEL_REDUCTION_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_map (e:(B->bool)->A)
     (ec_vreduce L v m
       (group_pow (ec_group (L:B ring,b1,b2,b3,b4,b6)) Q N)) =
    group_pow (ec_group (k,a1,a2,a3,a4,a6))
     (ec_map e (ec_vreduce L v m Q)) N`
  SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`Q:(B#B)option`; `N:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group (L:B ring,b1,b2,b3,b4,b6)`; `Q:(B#B)option`; `N:num`; `l:num`]
   CYCLIC_SUBGROUP_POW_GENERATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6)) {Q})
    subgroup_of ec_group (L,b1,b2,b3,b4,b6) /\
    cyclic_group
     (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6))
       (group_carrier
         (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6)) {Q}))) /\
    FINITE
     (group_carrier
       (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6)) {Q})) /\
    CARD
     (group_carrier
       (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6)) {Q})) =
    N * l`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
                SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
                CYCLIC_GROUP_GENERATED] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER; MULT_EQ_0];
      DISCH_TAC THEN ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER]];
    ALL_TAC] THEN
  ABBREV_TAC
   `gN = group_carrier
          (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6))
            {group_pow (ec_group (L,b1,b2,b3,b4,b6)) Q N})` THEN
  ABBREV_TAC
   `gQ = group_carrier
          (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6)) {Q})` THEN
  MP_TAC(ISPECL
   [`L:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `gN:(B#B)option->bool`; `gQ:(B#B)option->bool`] VELU_COMPOSE_JINV) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `gN:(B#B)option->bool`; `gQ:(B#B)option->bool`]
   VELU_MAP_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "card") ASSUME_TAC)) THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "card" MP_TAC THEN ASM_REWRITE_TAC[EQ_MULT_RCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism on a generated subfield restricts to a smaller generated   *)
(* subfield; an element algebraic over the subfield generated by a set       *)
(* inside the image of a monomorphism f is algebraic along f.                *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_RESTRICT_SUBFIELD_GENERATED = prove
 (`!(f:A->B) r r' s s'.
        ring_homomorphism (subfield_generated r s',r') f /\
        ring_carrier (subfield_generated r s) SUBSET
        ring_carrier (subfield_generated r s')
        ==> ring_homomorphism (subfield_generated r s,r') f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED; SUBSET;
              FORALL_IN_IMAGE] THEN
  SMT_TAC[]);;

let ALGEBRAIC_OVER_GENERATED_IN_IMAGE = prove
 (`!(f:A->B) r l s x.
        field l /\ ring_monomorphism (r,l) f /\
        s SUBSET IMAGE f (ring_carrier r) /\
        algebraic_over (subfield_generated l s,l) I x
        ==> algebraic_over (r,l) f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `r:A ring`; `l:B ring`; `x:B`]
    ALGEBRAIC_OVER_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ALGEBRAIC_OVER_SUBRING_GENERATED_MONO THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:B->B`; `l:B ring`; `l:B ring`; `s:B->bool`; `x:B`]
    ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_REFL] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two embeddings of the function field of X_0(N) given by a model at    *)
(* the level N l: ps on the subfield, and ps after the substitution          *)
(* q -> q^l. Both are models (the second with the invariant ps (j(q^l)),     *)
(* which is transcendental over k, and L is algebraic over it: exchange),    *)
(* and they differ by an automorphism of L over k (uniqueness of the         *)
(* algebraic closure).                                                       *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_QEXPAND_AUTOMORPHISM = prove
 (`!(k:A ring) (L:B ring) h t N l ps.
        algebraically_closed_field k /\ algebraically_closed_field L /\
        field_extension (k,L) h /\ transcendental_over (k,L) h t /\
        algebraic_extension
         (subfield_generated L (t INSERT IMAGE h (ring_carrier k)),L) I /\
        ~(N = 0) /\ ~(l = 0) /\
        ring_homomorphism (x0_function_field k (N * l),L) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        x0_function_field k N = x0_function_field_full k N /\
        x0_function_field k (N * l) = x0_function_field_full k (N * l)
        ==> ring_carrier (x0_function_field k N) SUBSET
            ring_carrier (x0_function_field k (N * l)) /\
            (!x. x IN ring_carrier (x0_function_field k N)
                 ==> laurent_qexpand k l x IN
                     ring_carrier (x0_function_field k (N * l))) /\
            (!d. d divides N * l
                 ==> laurent_qexpand k d (modular_jq k) IN
                     ring_carrier (x0_function_field k (N * l))) /\
            ring_homomorphism (x0_function_field k N,L) ps /\
            ring_homomorphism (x0_function_field k N,L)
             (ps o laurent_qexpand k l) /\
            transcendental_over (k,L) h
             (ps (laurent_qexpand k l (modular_jq k))) /\
            algebraic_extension
             (subfield_generated L
               (ps (laurent_qexpand k l (modular_jq k)) INSERT
                IMAGE h (ring_carrier k)),L) I /\
            ?sg si. ring_isomorphisms (L,L) (sg,si) /\
                    (!c. c IN ring_carrier k ==> sg (h c) = h c) /\
                    (!x. x IN ring_carrier (x0_function_field k N)
                         ==> sg (ps x) = ps (laurent_qexpand k l x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (let hd = fst(strip_comb(rhs(concl th))) in
     is_const hd && fst(dest_const hd) = "x0_function_field_full")))) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (L:B ring) /\ ~(N * l = 0) /\
    ring_monomorphism (k,L) (h:A->B) /\ ring_homomorphism (k,L) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; MULT_EQ_0] THEN
    UNDISCH_TAC `field_extension (k:A ring,L:B ring) h` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (x0_function_field (k:A ring) N) SUBSET
    ring_carrier (x0_function_field k (N * l))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`; `N * l`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (x0_function_field (k:A ring) N)
        ==> laurent_qexpand k l x IN
            ring_carrier (x0_function_field k (N * l))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `N:num`; `l:num`]
      X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d divides N * l
        ==> laurent_qexpand k d (modular_jq (k:A ring)) IN
            ring_carrier (x0_function_field k (N * l))`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `x0_function_field (k:A ring) (N * l)`)) THEN
    REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[MC_X0_FULL_GENS; IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides N * l` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (k:A ring) N,L)
     (ps:(((1->num)->A)#((1->num)->A)->bool)->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (x0_function_field (k:A ring) (N * l),L)
       (ps:(((1->num)->A)#((1->num)->A)->bool)->B)` THEN
    UNDISCH_TAC
     `ring_carrier (x0_function_field (k:A ring) N) SUBSET
      ring_carrier (x0_function_field k (N * l))` THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_HOMOMORPHISM_RESTRICT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (k:A ring) N,L)
     ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) o laurent_qexpand k l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `x0_function_field (k:A ring) (N * l)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
     [x0_function_field] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED THEN
    CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM x0_function_field] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `N * l`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,x0_function_field (k:A ring) (N * l))
     (laurent_const k) /\
    ring_homomorphism (k,x0_function_field (k:A ring) N) (laurent_const k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> laurent_const (k:A ring) c IN
             ring_carrier (x0_function_field k N)) /\
    modular_jq (k:A ring) IN ring_carrier (x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k,x0_function_field (k:A ring) N)
         (laurent_const k)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `N:num`]
        X0_FUNCTION_FIELD_GENERATORS_IN_CARRIER) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (x0_function_field (k:A ring) (N * l),L)
     (ps:(((1->num)->A)#((1->num)->A)->bool)->B) /\
    ring_monomorphism (x0_function_field (k:A ring) N,L) ps /\
    ring_monomorphism (x0_function_field (k:A ring) N,L)
     (ps o laurent_qexpand k l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k l (modular_jq (k:A ring)) IN
    ring_carrier (x0_function_field k (N * l))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!d. d divides N * l
          ==> laurent_qexpand k d (modular_jq (k:A ring)) IN
              ring_carrier (x0_function_field k (N * l))` THEN
    DISCH_THEN MATCH_MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k,L) (h:A->B)
     ((ps:(((1->num)->A)#((1->num)->A)->bool)->B)
       (laurent_qexpand k l (modular_jq (k:A ring))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (x0_function_field (k:A ring) (N * l),L)
         (ps:(((1->num)->A)#((1->num)->A)->bool)->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `N:num`]
        X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
      ASM_REWRITE_TAC[transcendental_over] THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`laurent_const (k:A ring)`;
        `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) o
         laurent_qexpand (k:A ring) l`;
        `k:A ring`; `x0_function_field (k:A ring) N`; `L:B ring`;
        `modular_jq (k:A ring)`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN EXISTS_TAC `h:A->B` THEN
      ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST]];
    ALL_TAC] THEN
  ABBREV_TAC
   `t' = (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
          (laurent_qexpand k l (modular_jq (k:A ring)))` THEN
  SUBGOAL_THEN `(t':B) IN ring_carrier L /\ (t:B) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,L) (h:A->B) t'` THEN
    UNDISCH_TAC `transcendental_over (k,L) (h:A->B) t` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (subfield_generated L ((t':B) INSERT IMAGE (h:A->B) (ring_carrier k)),L)
     I`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_extension; field_extension] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_MONOMORPHISM_SUBFIELD_INCLUSION] THEN
    SUBGOAL_THEN
     `!u:B. u INSERT IMAGE (h:A->B) (ring_carrier k) =
            IMAGE h (ring_carrier k) UNION {u}`
     (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th]))
    THENL [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B. x IN ring_carrier L ==> x IN algebraic_span (k,L) (h:A->B) {t}`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `algebraic_extension
         (subfield_generated L (IMAGE (h:A->B) (ring_carrier k) UNION {t}),L)
         I` THEN
      ASM_SIMP_TAC[ALGEBRAIC_SPAN_FIELD; IN_ELIM_THM; algebraic_extension] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B) IN algebraic_span (k,L) (h:A->B) {t'}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_SPAN_EXCHANGE THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `L:B ring`]
        ALGEBRAIC_SPAN_EMPTY) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      UNDISCH_TAC `transcendental_over (k,L) (h:A->B) t'` THEN
      SIMP_TAC[transcendental_over];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN algebraic_span (k,L) (h:A->B) {t'}` MP_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `L:B ring`; `{t':B}`]
        ALGEBRAIC_SPAN_SPAN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`h:A->B`; `k:A ring`; `L:B ring`; `{t:B}`;
        `algebraic_span (k,L) (h:A->B) {t'}`] ALGEBRAIC_SPAN_MONO) THEN
      ASM_REWRITE_TAC[SING_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[ALGEBRAIC_SPAN_FIELD; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x0_function_field (k:A ring) N`; `L:B ring`; `L:B ring`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) o
     laurent_qexpand (k:A ring) l`] ALGEBRAIC_CLOSURE_UNIQUE_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN CONJ_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_GENERATED_IN_IMAGE THENL
     [EXISTS_TAC `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `c:A` THEN DISCH_TAC THEN
          EXISTS_TAC `laurent_const (k:A ring) c` THEN ASM_SIMP_TAC[]];
        UNDISCH_TAC
         `algebraic_extension
           (subfield_generated L
             ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),L) I` THEN
        REWRITE_TAC[algebraic_extension] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      EXISTS_TAC `(t':B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[o_THM];
          X_GEN_TAC `c:A` THEN DISCH_TAC THEN
          EXISTS_TAC `laurent_const (k:A ring) c` THEN
          ASM_SIMP_TAC[o_THM; LAURENT_QEXPAND_CONST]];
        UNDISCH_TAC
         `algebraic_extension
           (subfield_generated L
             ((t':B) INSERT IMAGE (h:A->B) (ring_carrier k)),L) I` THEN
        REWRITE_TAC[algebraic_extension] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->B`
   (CONJUNCTS_THEN2 MP_TAC (ASSUME_TAC o REWRITE_RULE[o_THM]))) THEN
  REWRITE_TAC[ring_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC `si:B->B`) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`sg:B->B`; `si:B->B`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `laurent_const (k:A ring) c` o check (fun th ->
    is_forall(concl th) && free_in `sg:B->B` (concl th))) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]);;

(* ------------------------------------------------------------------------- *)
(* A constant that lies in the maximal ideal of a valuation ring with        *)
(* residue isomorphism splitting the constants is zero.                      *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_CONSTANT_NOT_IN_IDEAL = prove
 (`!(k:A ring) (L:B ring) h v m e c.
        valuation_subring L v /\ maximal_ideal (subring_generated L v) m /\
        ring_isomorphism (quotient_ring (subring_generated L v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated L v) m (h c)) = c) /\
        c IN ring_carrier k /\ h c IN m
        ==> c = ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun u -> is_const u && fst(dest_const u) = "ring_coset"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated L v) m ((h:A->B) c) =
    ring_0 (quotient_ring (subring_generated L v) m)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Three lemmas on images, used once each in the main proof.                 *)
(* ------------------------------------------------------------------------- *)

let X0_TOWER_IMAGE_TRANSPORT = prove
 (`!(f1:A->D) (sgm:A->B) (k2:B->C) (k3:C->B) (gr:C->D) s d.
        (!p. p IN s ==> f1 p = gr (k2 (sgm p))) /\
        IMAGE sgm s = IMAGE k3 d /\
        (!y. y IN d ==> k2 (k3 y) = y)
        ==> IMAGE f1 s = IMAGE gr d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN SMT_TAC[]);;

let X0_TOWER_IMAGE_QUOTIENT = prove
 (`!(ga:D->E) (red3:C->D) (ph:B->C) (red2:B->F) (vm:F->D) (kap:A->B) s h.
        (!z. z IN IMAGE kap s ==> red3 (ph z) = vm (red2 z)) /\
        IMAGE (\p. red2 (kap p)) s = h
        ==> IMAGE (\y. ga (red3 y)) (IMAGE ph (IMAGE kap s)) =
            IMAGE ga (IMAGE vm h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `p:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[]);;

let X0_TOWER_IMAGE_POWERS = prove
 (`!(f:A->B) (p1:A->A) (p2:B->B) s sn h.
        sn = IMAGE p1 s /\ (!p. p IN s ==> f (p1 p) = p2 (f p)) /\
        IMAGE f s = h
        ==> IMAGE f sn = IMAGE p2 h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: the two restrictions of a place of X_0(N l), in every   *)
(* model with the values of the invariants j(q^d).                           *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_TOWER_PLACE_RESTRICTIONS = prove
 (`!(k:A ring) (L:B ring) h t N l ps C y' a1 a2 a3 a4 a6.
        algebraically_closed_field k /\ algebraically_closed_field L /\
        field_extension (k,L) h /\ transcendental_over (k,L) h t /\
        algebraic_extension
         (subfield_generated L (t INSERT IMAGE h (ring_carrier k)),L) I /\
        ~(N = 0) /\ prime l /\ ~(ring_char k divides N * l) /\
        ring_homomorphism (x0_function_field k (N * l),L) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        C subgroup_of ec_group (ec_ofj L t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj L t)) C) /\
        C HAS_SIZE (N * l) /\
        (!d H. d divides N * l /\
               H subgroup_of ec_group (ec_ofj L t) /\ H SUBSET C /\
               H HAS_SIZE d /\
               laurent_qexpand k d (modular_jq k) IN
               ring_carrier (x0_function_field k (N * l))
               ==> ps (laurent_qexpand k d (modular_jq k)) =
                   ec_jinv (ec_velu (ec_ofj L t) H)) /\
        x0_function_field k N = x0_function_field_full k N /\
        x0_function_field k (N * l) = x0_function_field_full k (N * l) /\
        extension_degree (x0_function_field k 1,x0_function_field k N) I =
        dedekind_psi N /\
        extension_degree
         (x0_function_field k 1,x0_function_field k (N * l)) I =
        dedekind_psi (N * l) /\
        curve_place (k,x0_function_field k (N * l)) (laurent_const k) y' /\
        modular_jq k IN y' /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_jinv (k,a1,a2,a3,a4,a6) =
        curve_eval (k,x0_function_field k (N * l)) (laurent_const k) y'
                   (modular_jq k)
        ==> ?H. H subgroup_of ec_group (k,a1,a2,a3,a4,a6) /\
                cyclic_group
                 (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
                H HAS_SIZE (N * l) /\
                place_ramification_j k (N * l) y' *
                CARD {c | c IN ec_aut (k,a1,a2,a3,a4,a6) /\
                          IMAGE (ec_cov_point k c) H = H} =
                CARD (ec_aut (k,a1,a2,a3,a4,a6)) /\
                (!g. g IN ec_covs k /\
                     ec_cov
                      (ec_velu (k,a1,a2,a3,a4,a6)
                        {P | P IN H /\
                             group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l =
                             NONE}) g =
                     (k,a1,a2,a3,a4,a6) /\
                     IMAGE (ec_cov_point k g)
                      (IMAGE
                        (ec_velu_map (k,a1,a2,a3,a4,a6)
                          {P | P IN H /\
                               group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l =
                               NONE}) H) =
                     IMAGE (\P. group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l) H
                     ==> {c | c IN ring_carrier (x0_function_field k N) /\
                              c IN y'} =
                         {c | c IN ring_carrier (x0_function_field k N) /\
                              laurent_qexpand k l c IN y'})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (L:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * l = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides N)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_char (k:A ring) divides N * l)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN SIMP_TAC[DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (k:A ring) (N * l) = ring_0 k) /\
    ~(ring_of_num (k:A ring) N = ring_0 k) /\
    ring_monomorphism (k,L) (h:A->B) /\ ring_homomorphism (k,L) h`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    UNDISCH_TAC `field_extension (k:A ring,L:B ring) h` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `N:num`; `l:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`]
   X0_MODEL_QEXPAND_AUTOMORPHISM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (let hd = fst(strip_comb(rhs(concl th))) in
     is_const hd && fst(dest_const hd) = "x0_function_field_full")))) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `ring_monomorphism (L,L) (sg:B->B)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_monomorphism] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC `!x:B. x IN ring_carrier L ==> (si:B->B) (sg x) = x` THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `x:B` th) THEN MP_TAC(SPEC `y:B` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier L ==> (sg:B->B) x IN ring_carrier L) /\
    (!x:B. x IN ring_carrier L ==> (si:B->B) x IN ring_carrier L) /\
    (sg:B->B) (ring_0 L) = ring_0 L /\ (si:B->B) (ring_0 L) = ring_0 L`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (L,L) (sg:B->B)` THEN
    UNDISCH_TAC `ring_homomorphism (L,L) (si:B->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier L /\ ~(t = ring_0 L) /\
    ~(t = ring_of_num L 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `transcendental_over (k:A ring,L:B ring) h t` THEN
      SIMP_TAC[transcendental_over];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`]
      TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:B->B) t =
    (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (laurent_qexpand k l (modular_jq (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `modular_jq (k:A ring)` o check (fun th ->
      is_forall(concl th) && free_in `sg:B->B` (concl th) &&
      free_in `laurent_qexpand (k:A ring) l` (concl th))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[X0_FUNCTION_FIELD_GENERATORS_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC
     `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) (modular_jq k) = t` THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `t' = (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
          (laurent_qexpand k l (modular_jq (k:A ring)))` THEN
  SUBGOAL_THEN `(t':B) IN ring_carrier L` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k:A ring,L:B ring) h t'` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `sg:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN `ec_ofj (L:B ring) t = (L,c1,c2,c3,c4,c6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `~(ec_disc (L:B ring,c1,c2,c3,c4,c6) = ring_0 L) /\
    ~(ec_disc (L:B ring,(sg:B->B) c1,sg c2,sg c3,sg c4,sg c6) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `t:B`] EC_OFJ_DISC_UNIT);
      MP_TAC(ISPECL [`L:B ring`; `t':B`] EC_OFJ_DISC_UNIT)] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:B->B) c1 IN ring_carrier L /\ sg c2 IN ring_carrier L /\
    sg c3 IN ring_carrier L /\ sg c4 IN ring_carrier L /\
    sg c6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (laurent_qexpand k (N * l) (modular_jq (k:A ring))) =
    ec_jinv (ec_velu (L:B ring,c1,c2,c3,c4,c6) C)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun u ->
        is_const u && fst(dest_const u) = "ec_velu"))
        (concl th))) THEN
    ASM_SIMP_TAC[DIVIDES_REFL; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg0. sg0 IN group_carrier
                  (galois_group
                    (subfield_generated L
                      ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),L) I)
          ==> ((!x. x IN ring_carrier (x0_function_field (k:A ring) (N * l))
                    ==> sg0 ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
                        ps x) <=>
               IMAGE (ec_map sg0) C = C)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg0:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC X0_FUNCTION_FIELD_TORSION_MODEL_STABILIZER_OF_DEGREE THEN
    MAP_EVERY EXISTS_TAC [`L:B ring`; `h:A->B`; `t:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `N * l`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `C:(B#B)option->bool`;
    `y':(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] X0_MODEL_PLACE_GOOD_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (let hd = fst(strip_comb(rhs(concl th))) in
     is_const hd && fst(dest_const hd) = "curve_eval"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`v:B->bool`; `m:B->bool`; `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`;
    `b4:B`; `b6:B`; `kap:B#B#B#B`; `H:(A#A)option->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "H")) THEN
  SUBGOAL_THEN
   `!y. y IN y' <=>
        y IN ring_carrier (x0_function_field (k:A ring) (N * l)) /\
        (ps:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "y'")) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    fst(dest_var(rhs(concl th))) = "y'")) THEN
  MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z:B. z IN v ==> z IN ring_carrier L) /\
    (!z:B. z IN m ==> z IN v) /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN v)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier L` THEN
    UNDISCH_TAC `(m:B->bool) SUBSET v` THEN
    UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b1:B) IN ring_carrier L /\ b2 IN ring_carrier L /\
    b3 IN ring_carrier L /\ b4 IN ring_carrier L /\ b6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group (L:B ring,c1,c2,c3,c4,c6)`; `C:(B#B)option->bool`; `N * l`]
   GROUP_CYCLIC_SUBGROUP_HAS_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:(B#B)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?ku kr ks kt:B. (kap:B#B#B#B) = (ku,kr,ks,kt)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ku:B) IN ring_carrier L /\ ~(ku = ring_0 L) /\ kr IN ring_carrier L /\
    ks IN ring_carrier L /\ kt IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(ku:B,kr:B,ks:B,kt:B) IN ec_covs L` THEN
    REWRITE_TAC[IN_EC_COVS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
    `ku:B`; `kr:B`; `ks:B`; `kt:B`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  ABBREV_TAC `Q = ec_cov_point (L:B ring) (ku,kr,ks,kt) Q0` THEN
  SUBGOAL_THEN
   `(Q:(B#B)option) IN group_carrier (ec_group (L,b1,b2,b3,b4,b6)) /\
    group_element_order (ec_group (L:B ring,b1,b2,b3,b4,b6)) Q = N * l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (ec_group (L:B ring,c1,c2,c3,c4,c6),ec_group (L,b1,b2,b3,b4,b6))
         (ec_cov_point L (ku,kr,ks,kt))` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ec_cov_point (L:B ring) (ku,kr,ks,kt)`;
        `ec_group (L:B ring,c1,c2,c3,c4,c6)`;
        `ec_group (L:B ring,b1,b2,b3,b4,b6)`; `Q0:(B#B)option`]
       GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[group_monomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q:(B#B)option) IN ec_points (L,b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(Q:(B#B)option) IN group_carrier (ec_group (L,b1,b2,b3,b4,b6))` THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6)) {Q}) =
    IMAGE (ec_cov_point L (ku,kr,ks,kt)) C`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
      `ec_group (L:B ring,b1,b2,b3,b4,b6)`;
      `ec_cov_point (L:B ring) (ku,kr,ks,kt)`; `Q0:(B#B)option`]
     CYCLIC_SUBGROUP_HOMOMORPHIC_IMAGE_GENERATED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (L:B ring) (N * l) IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
      `e:(B->bool)->A`; `ring_of_num (k:A ring) (N * l)`]
     VALUATION_RESIDUE_CONSTANT_NOT_IN_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `Q:(B#B)option`; `N:num`;
    `l:num`] EC_GOOD_MODEL_VELU_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`] THEN
  ABBREV_TAC
   `qN = group_pow (ec_group (L:B ring,b1,b2,b3,b4,b6)) Q N` THEN
  ABBREV_TAC
   `ph = ec_velu_map (L:B ring,b1,b2,b3,b4,b6)
          (group_carrier
            (subgroup_generated (ec_group (L,b1,b2,b3,b4,b6)) {qN}))` THEN
  ABBREV_TAC `rQ = ec_map (e:(B->bool)->A) (ec_vreduce L v m Q)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
   EC_GOOD_MODEL_REDUCTION_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (L:B ring,c1,c2,c3,c4,c6),ec_group (k:A ring,a1,a2,a3,a4,a6))
     (\P. ec_map (e:(B->bool)->A)
           (ec_vreduce L v m (ec_cov_point L (ku,kr,ks,kt) P)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
      `ec_group (L:B ring,b1,b2,b3,b4,b6)`;
      `ec_group (k:A ring,a1,a2,a3,a4,a6)`;
      `ec_cov_point (L:B ring) (ku,kr,ks,kt)`;
      `\P. ec_map (e:(B->bool)->A) (ec_vreduce (L:B ring) v m P)`]
     GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rQ:(A#A)option) IN group_carrier (ec_group (k,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (ec_group (L:B ring,b1,b2,b3,b4,b6),
        ec_group (k:A ring,a1,a2,a3,a4,a6))
       (\P. ec_map (e:(B->bool)->A) (ec_vreduce L v m P))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:(B#B)option` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (ec_group (k:A ring,a1,a2,a3,a4,a6)) {rQ}) = H`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
      `ec_group (k:A ring,a1,a2,a3,a4,a6)`;
      `\P. ec_map (e:(B->bool)->A)
            (ec_vreduce L v m (ec_cov_point (L:B ring) (ku,kr,ks,kt) P))`;
      `Q0:(B#B)option`] CYCLIC_SUBGROUP_HOMOMORPHIC_IMAGE_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{P | P IN H /\
         group_pow (ec_group (k:A ring,a1,a2,a3,a4,a6)) P l = NONE} =
    group_carrier
     (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6))
       {group_pow (ec_group (k,a1,a2,a3,a4,a6)) rQ N})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (k:A ring,a1,a2,a3,a4,a6)`; `rQ:(A#A)option`; `N:num`;
      `l:num`] CYCLIC_SUBGROUP_TORSION_PART_GENERATED) THEN
    ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  EXISTS_TAC `H:(A#A)option->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A#A#A#A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num (L:B ring) (N * l) = ring_0 L) /\
    ~(ring_of_num (L:B ring) N = ring_0 L) /\
    ~(ring_of_num (L:B ring) l = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_of_num (L:B ring) (N * l) IN m)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_NUM_MUL; GSYM DE_MORGAN_THM; CONTRAPOS_THM] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(ONCE_REWRITE_RULE[MULT_SYM] (ISPECL
   [`ec_group (L:B ring,c1,c2,c3,c4,c6)`; `Q0:(B#B)option`; `l:num`;
    `N:num`] CYCLIC_SUBGROUP_POW_GENERATED)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `CN = group_carrier
          (subgroup_generated (ec_group (L:B ring,c1,c2,c3,c4,c6))
            {group_pow (ec_group (L,c1,c2,c3,c4,c6)) Q0 l})` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group (L:B ring,c1,c2,c3,c4,c6)`; `Q0:(B#B)option`; `N:num`;
    `l:num`] CYCLIC_SUBGROUP_POW_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `CL = group_carrier
          (subgroup_generated (ec_group (L:B ring,c1,c2,c3,c4,c6))
            {group_pow (ec_group (L,c1,c2,c3,c4,c6)) Q0 N})` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\P. group_pow (ec_group (L:B ring,c1,c2,c3,c4,c6)) P l) C = CN`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (L:B ring,c1,c2,c3,c4,c6)`; `Q0:(B#B)option`; `l:num`]
     CYCLIC_SUBGROUP_POW_IMAGE_GENERATED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (laurent_qexpand k N (modular_jq (k:A ring))) =
    ec_jinv (ec_velu (L:B ring,c1,c2,c3,c4,c6) CN) /\
    ec_jinv (ec_velu (L:B ring,c1,c2,c3,c4,c6) CL) = t'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun u ->
          is_const u && fst(dest_const u) = "ec_velu"))
          (concl th))) THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      FIRST_ASSUM(MP_TAC o SPECL [`l:num`; `CL:(B#B)option->bool`] o
       check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun u ->
          is_const u && fst(dest_const u) = "ec_velu"))
          (concl th))) THEN
      ASM_SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg0. sg0 IN group_carrier
                  (galois_group
                    (subfield_generated L
                      ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),L) I) /\
          IMAGE (ec_map sg0) CN = CN
          ==> !x. x IN ring_carrier (x0_function_field (k:A ring) N)
                  ==> sg0 ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
                      ps x`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg0:B->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `N:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `CN:(B#B)option->bool`;
      `sg0:B->B`] X0_FUNCTION_FIELD_TORSION_MODEL_STABILIZER_OF_DEGREE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_jinv (L:B ring,w1,w2,w3,w4,w6) = t'` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) = `(L:B ring,w1:B,w2:B,w3:B,w4:B,w6:B)`)) THEN
    SUBGOAL_THEN
     `group_carrier
       (subgroup_generated (ec_group (L:B ring,b1,b2,b3,b4,b6)) {qN}) =
      IMAGE (ec_cov_point L (ku,kr,ks,kt)) CL`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
        `ec_group (L:B ring,b1,b2,b3,b4,b6)`;
        `ec_cov_point (L:B ring) (ku,kr,ks,kt)`;
        `group_pow (ec_group (L:B ring,c1,c2,c3,c4,c6)) Q0 N`]
       CYCLIC_SUBGROUP_HOMOMORPHIC_IMAGE_GENERATED) THEN
      MP_TAC(ISPECL
       [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
        `ec_group (L:B ring,b1,b2,b3,b4,b6)`;
        `ec_cov_point (L:B ring) (ku,kr,ks,kt)`]
       GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `ku:B`; `kr:B`; `ks:B`; `kt:B`; `CL:(B#B)option->bool`; `l:num`]
     VELU_JINV_COV_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w1:B) IN ring_carrier L /\ w2 IN ring_carrier L /\
    w3 IN ring_carrier L /\ w4 IN ring_carrier L /\ w6 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc (L:B ring,w1,w2,w3,w4,w6) = ring_0 L)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_unit (subring_generated L v)
       (ec_disc (L:B ring,w1,w2,w3,w4,w6))` THEN
    ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_jinv (L:B ring,(sg:B->B) c1,sg c2,sg c3,sg c4,sg c6) = t'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `t':B`] EC_OFJ_JINV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`;
    `(sg:B->B) c1`; `(sg:B->B) c2`; `(sg:B->B) c3`; `(sg:B->B) c4`;
    `(sg:B->B) c6`] EC_JINV_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[ec_isomorphic] THEN
  MAP_EVERY (fun x -> DISCH_THEN(X_CHOOSE_THEN x MP_TAC))
   [`u3:B`; `r3:B`; `s3:B`; `t3:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(u3:B) IN ring_carrier L /\ ~(u3 = ring_0 L) /\ r3 IN ring_carrier L /\
    s3 IN ring_carrier L /\ t3 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u3:B,r3:B,s3:B,t3:B) IN ec_covs L` THEN
    REWRITE_TAC[IN_EC_COVS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u2 r2 s2 t2:B. ec_cov_inv (L:B ring) (u3,r3,s3,t3) = (u2,r2,s2,t2)`
   (REPEAT_TCL CHOOSE_THEN ASSUME_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`;
    `(u3:B,r3:B,s3:B,t3:B)`] EC_COV_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u2:B) IN ring_carrier L /\ ~(u2 = ring_0 L) /\ r2 IN ring_carrier L /\
    s2 IN ring_carrier L /\ t2 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u2:B,r2:B,s2:B,t2:B) IN ec_covs L` THEN
    REWRITE_TAC[IN_EC_COVS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`;
    `u3:B`; `r3:B`; `s3:B`; `t3:B`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group (L:B ring,w1,w2,w3,w4,w6)`;
    `ec_group (L:B ring,(sg:B->B) c1,sg c2,sg c3,sg c4,sg c6)`;
    `ec_cov_point (L:B ring) (u3,r3,s3,t3)`;
    `IMAGE (ph:(B#B)option->(B#B)option)
      (IMAGE (ec_cov_point (L:B ring) (ku,kr,ks,kt)) C)`; `N:num`]
   CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `C2 = IMAGE (ec_cov_point (L:B ring) (u3,r3,s3,t3))
          (IMAGE (ph:(B#B)option->(B#B)option)
            (IMAGE (ec_cov_point L (ku,kr,ks,kt)) C))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_jinv
     (ec_velu (L:B ring,(sg:B->B) c1,sg c2,sg c3,sg c4,sg c6) C2) =
    (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (laurent_qexpand k l (laurent_qexpand k N (modular_jq (k:A ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:num`; `N:num`; `modular_jq (k:A ring)`]
      LAURENT_QEXPAND_QEXPAND) THEN
    ASM_SIMP_TAC[MODULAR_JQ] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `l * N = N * l` SUBST1_TAC THENL
     [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`L:B ring`; `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`;
      `u3:B`; `r3:B`; `s3:B`; `t3:B`;
      `IMAGE (ph:(B#B)option->(B#B)option)
        (IMAGE (ec_cov_point (L:B ring) (ku,kr,ks,kt)) C)`; `N:num`]
     VELU_JINV_COV_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
      `ku:B`; `kr:B`; `ks:B`; `kt:B`; `C:(B#B)option->bool`; `N * l`]
     VELU_JINV_COV_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `L:B ring`; `sg:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
    `c6:B`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier (ec_group (L:B ring,c1,c2,c3,c4,c6)) /\
          y IN group_carrier (ec_group (L,c1,c2,c3,c4,c6)) /\
          ec_map (sg:B->B) x = ec_map sg y
          ==> x = y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_MAP_MONOMORPHISM_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`L:B ring`; `L:B ring`; `sg:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`] THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
    `ec_group (L:B ring,(sg:B->B) c1,sg c2,sg c3,sg c4,sg c6)`;
    `ec_map (sg:B->B)`; `CN:(B#B)option->bool`; `N:num`]
   CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_jinv
     (ec_velu (L:B ring,(sg:B->B) c1,sg c2,sg c3,sg c4,sg c6)
       (IMAGE (ec_map sg) CN)) =
    (ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (laurent_qexpand k l (laurent_qexpand k N (modular_jq (k:A ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:B ring`; `L:B ring`; `sg:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `CN:(B#B)option->bool`]
     VELU_JINV_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) =
      `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
        (laurent_qexpand k N (modular_jq (k:A ring)))`)) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && free_in `sg:B->B` (concl th) &&
      free_in `laurent_qexpand (k:A ring) l` (concl th))) THEN
    ASM_SIMP_TAC[MODULAR_JQN_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `t':B`; `N:num`;
    `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) o
     laurent_qexpand (k:A ring) l`;
    `C2:(B#B)option->bool`;
    `(sg:B->B) c1`; `(sg:B->B) c2`; `(sg:B->B) c3`; `(sg:B->B) c4`;
    `(sg:B->B) c6`] X0_MODEL_JINV_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`IMAGE (ec_map (sg:B->B)) CN`; `C2:(B#B)option->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ABBREV_TAC `v' = {x:B | x IN ring_carrier L /\ (sg:B->B) x IN v}` THEN
  ABBREV_TAC `m' = {x:B | x IN ring_carrier L /\ (sg:B->B) x IN m}` THEN
  SUBGOAL_THEN
   `(!x:B. x IN v' <=> x IN ring_carrier L /\ (sg:B->B) x IN v) /\
    (!x:B. x IN m' <=> x IN ring_carrier L /\ (sg:B->B) x IN m)`
   (CONJUNCTS_THEN2 (LABEL_TAC "vdef") (LABEL_TAC "mdef"))
  THENL
   [MAP_EVERY EXPAND_TAC ["v'"; "m'"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sg:B->B`; `L:B ring`; `L:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `v':B->bool`; `m':B->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET v'` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`] VALUATION_RESIDUE_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t':B` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `j1 = (e:(B->bool)->A) (ring_coset (subring_generated L v) m t')` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub L (t:B) ((h:A->B) j1) IN m'` ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->B) j1 IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "mdef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `sg:B->B`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`t:B`; `(h:A->B) j1`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `v':B->bool`; `m':B->bool`;
    `j1:A`] X0_MODEL_VALUATION_RESIDUE_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':(B->bool)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:B ring`; `L:B ring`; `h:A->B`; `h:A->B`; `sg:B->B`;
    `v':B->bool`; `m':B->bool`; `v:B->bool`; `m:B->bool`;
    `e':(B->bool)->A`; `e:(B->bool)->A`] EC_VREDUCE_FIELD_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr1") (LABEL_TAC "tr2")) THEN
  SUBGOAL_THEN
   `((si:B->B) w1 IN ring_carrier L /\ si w2 IN ring_carrier L /\
     si w3 IN ring_carrier L /\ si w4 IN ring_carrier L /\
     si w6 IN ring_carrier L) /\
    (si w1 IN v' /\ si w2 IN v' /\ si w3 IN v' /\ si w4 IN v' /\
     si w6 IN v')`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vdef" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e':(B->bool)->A)
     (ring_coset (subring_generated L v') m' ((si:B->B) w1)) =
    (e:(B->bool)->A) (ring_coset (subring_generated L v) m w1) /\
    e' (ring_coset (subring_generated L v') m' (si w2)) =
    e (ring_coset (subring_generated L v) m w2) /\
    e' (ring_coset (subring_generated L v') m' (si w3)) =
    e (ring_coset (subring_generated L v) m w3) /\
    e' (ring_coset (subring_generated L v') m' (si w4)) =
    e (ring_coset (subring_generated L v) m w4) /\
    e' (ring_coset (subring_generated L v') m' (si w6)) =
    e (ring_coset (subring_generated L v) m w6)`
  STRIP_ASSUME_TAC THENL
   [(let tr w =
        USE_THEN "tr1" (MP_TAC o SPEC (mk_comb(`si:B->B`,w))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         (mk_eq(mk_comb(`sg:B->B`,mk_comb(`si:B->B`,w)),w)) SUBST1_TAC
        THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(ACCEPT_TAC o SYM) in
      REPEAT CONJ_TAC THENL
       (map tr [`w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`]));
    ALL_TAC] THEN
  SUBGOAL_THEN `~((si:B->B) u2 = ring_0 L)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(u2:B = ring_0 L)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(sg:B->B) (si (u2:B)) = u2` (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((si:B->B) u2,si r2,si s2,si t2) IN ec_covs (L:B ring) /\
    ec_cov (L:B ring,c1,c2,c3,c4,c6) ((si:B->B) u2,si r2,si s2,si t2) =
    (L,si w1,si w2,si w3,si w4,si w6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IN_EC_COVS] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`L:B ring`; `L:B ring`; `si:B->B`;
        `(sg:B->B) c1`; `(sg:B->B) c2`; `(sg:B->B) c3`; `(sg:B->B) c4`;
        `(sg:B->B) c6`; `u2:B`; `r2:B`; `s2:B`; `t2:B`;
        `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`] WVF_COV_HOM) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (subring_generated L v')
     (ec_disc (L:B ring,(si:B->B) w1,si w2,si w3,si w4,si w6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`L:B ring`; `L:B ring`; `si:B->B`; `w1:B`; `w2:B`; `w3:B`; `w4:B`;
      `w6:B`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_unit (subring_generated L v)
       (ec_disc (L:B ring,w1,w2,w3,w4,w6))` THEN
    UNDISCH_TAC `~(ec_disc (L:B ring,w1,w2,w3,w4,w6) = ring_0 L)` THEN
    ABBREV_TAC `D0 = ec_disc (L:B ring,w1,w2,w3,w4,w6)` THEN
    DISCH_TAC THEN
    USE_THEN "vdef" (fun th ->
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT; th]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(D0:B) IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((si:B->B) D0 = ring_0 L)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(D0:B = ring_0 L)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(sg:B->B) (si (D0:B)) = D0` (SUBST1_TAC o SYM) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sg:B->B) (ring_inv L (si (D0:B))) = ring_inv L D0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `sg:B->B`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `(si:B->B) D0`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. P IN CN
         ==> P IN group_carrier (ec_group (L:B ring,c1,c2,c3,c4,c6)) /\
             P IN ec_points (L,c1,c2,c3,c4,c6)) /\
    (!Y. Y IN IMAGE (ph:(B#B)option->(B#B)option)
               (IMAGE (ec_cov_point (L:B ring) (ku,kr,ks,kt)) C)
         ==> Y IN ec_points (L,w1,w2,w3,w4,w6)) /\
    (!X. X IN IMAGE (ec_cov_point (L:B ring) (ku,kr,ks,kt)) C
         ==> X IN ec_points (L,b1,b2,b3,b4,b6)) /\
    (!P. P IN C
         ==> P IN group_carrier (ec_group (L:B ring,c1,c2,c3,c4,c6)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(CN:(B#B)option->bool) subgroup_of ec_group (L,c1,c2,c3,c4,c6)` THEN
    UNDISCH_TAC
     `IMAGE (ph:(B#B)option->(B#B)option)
       (IMAGE (ec_cov_point (L:B ring) (ku,kr,ks,kt)) C) subgroup_of
      ec_group (L,w1,w2,w3,w4,w6)` THEN
    UNDISCH_TAC
     `(C:(B#B)option->bool) subgroup_of ec_group (L,c1,c2,c3,c4,c6)` THEN
    MP_TAC(ISPECL
     [`ec_group (L:B ring,b1,b2,b3,b4,b6)`; `{Q:(B#B)option}`]
     SUBGROUP_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
           DISCH_TAC) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN
    ASM_SIMP_TAC[EC_GROUP; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE
     (\P. ec_cov_point k (g:A#A#A#A)
           (ec_map (e':(B->bool)->A)
             (ec_vreduce L v' m'
               (ec_cov_point (L:B ring) ((si:B->B) u2,si r2,si s2,si t2)
                 P)))) CN =
    IMAGE
     (\P. ec_map (e:(B->bool)->A)
           (ec_vreduce L v m (ec_cov_point (L:B ring) (ku,kr,ks,kt) P))) CN`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `IMAGE (\P. group_pow (ec_group (k:A ring,a1,a2,a3,a4,a6)) P l) H` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun u ->
          is_const u && fst(dest_const u) = "ec_velu_map")) (lhs(concl th)) &&
        can (find_term (fun u -> u = `g:A#A#A#A`)) (lhs(concl th)))) THEN
      MP_TAC(ISPECL
       [`ec_cov_point k (g:A#A#A#A)`;
        `\Y. ec_map (e:(B->bool)->A) (ec_vreduce (L:B ring) v m Y)`;
        `ph:(B#B)option->(B#B)option`;
        `\Z. ec_map (e:(B->bool)->A) (ec_vreduce (L:B ring) v m Z)`;
        `ec_velu_map (k:A ring,a1,a2,a3,a4,a6)
          (group_carrier
            (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6))
              {group_pow (ec_group (k,a1,a2,a3,a4,a6)) rQ N}))`;
        `ec_cov_point (L:B ring) (ku,kr,ks,kt)`;
        `C:(B#B)option->bool`; `H:(A#A)option->bool`]
       X0_TOWER_IMAGE_QUOTIENT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Z:(B#B)option` THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun u ->
            is_const u && fst(dest_const u) = "ec_velu_map")) (concl th))) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`\P. ec_cov_point k (g:A#A#A#A)
              (ec_map (e':(B->bool)->A)
                (ec_vreduce L v' m'
                  (ec_cov_point (L:B ring)
                    ((si:B->B) u2,si r2,si s2,si t2) P)))`;
        `ec_map (sg:B->B)`; `ec_cov_point (L:B ring) (u2,r2,s2,t2)`;
        `ec_cov_point (L:B ring) (u3,r3,s3,t3)`;
        `\Y. ec_cov_point k (g:A#A#A#A)
              (ec_map (e:(B->bool)->A) (ec_vreduce (L:B ring) v m Y))`;
        `CN:(B#B)option->bool`;
        `IMAGE (ph:(B#B)option->(B#B)option)
          (IMAGE (ec_cov_point (L:B ring) (ku,kr,ks,kt)) C)`]
       X0_TOWER_IMAGE_TRANSPORT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        MP_TAC(ISPECL
         [`L:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
          `(si:B->B) w1`; `(si:B->B) w2`; `(si:B->B) w3`; `(si:B->B) w4`;
          `(si:B->B) w6`; `((si:B->B) u2,(si:B->B) r2,(si:B->B) s2,
                           (si:B->B) t2)`;
          `P:(B#B)option`] EC_COV_POINT_IN_POINTS) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN] THEN
        DISCH_THEN(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
        USE_THEN "tr2" (MP_TAC o SPECL
         [`(si:B->B) w1`; `(si:B->B) w2`; `(si:B->B) w3`; `(si:B->B) w4`;
          `(si:B->B) w6`;
          `ec_cov_point (L:B ring) ((si:B->B) u2,si r2,si s2,si t2)
            (P:(B#B)option)`]) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MP_TAC(ISPECL
         [`L:B ring`; `L:B ring`; `sg:B->B`;
          `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
          `(si:B->B) u2`; `(si:B->B) r2`; `(si:B->B) s2`; `(si:B->B) t2`;
          `P:(B#B)option`] EC_MAP_COV_POINT) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `Y:(B#B)option` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`L:B ring`; `w1:B`; `w2:B`; `w3:B`; `w4:B`; `w6:B`;
          `(u3:B,r3:B,s3:B,t3:B)`; `Y:(B#B)option`] EC_COV_POINT_INV) THEN
        ASM_SIMP_TAC[]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC X0_TOWER_IMAGE_POWERS THEN
      MAP_EVERY EXISTS_TAC
       [`\P. group_pow (ec_group (L:B ring,c1,c2,c3,c4,c6)) P l`;
        `C:(B#B)option->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ec_group (L:B ring,c1,c2,c3,c4,c6)`;
        `ec_group (k:A ring,a1,a2,a3,a4,a6)`;
        `\P. ec_map (e:(B->bool)->A)
              (ec_vreduce L v m (ec_cov_point (L:B ring) (ku,kr,ks,kt) P))`]
       GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier (x0_function_field (k:A ring) N) /\
         (ps:(((1->num)->A)#((1->num)->A)->bool)->B) x IN v'} =
    {x | x IN ring_carrier (x0_function_field k N) /\ ps x IN v}`
  MP_TAC THENL
   [REMOVE_THEN "vdef" (K ALL_TAC) THEN REMOVE_THEN "mdef" (K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:B ring`; `h:A->B`; `t:B`; `N:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `CN:(B#B)option->bool`;
      `v':B->bool`; `m':B->bool`; `v:B->bool`; `m:B->bool`;
      `(si:B->B) w1`; `(si:B->B) w2`; `(si:B->B) w3`; `(si:B->B) w4`;
      `(si:B->B) w6`;
      `((si:B->B) u2,(si:B->B) r2,(si:B->B) s2,(si:B->B) t2)`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `(ku:B,kr:B,ks:B,kt:B)`;
      `e':(B->bool)->A`; `e:(B->bool)->A`; `g:A#A#A#A`]
     X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `c:((1->num)->A)#((1->num)->A)->bool` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:((1->num)->A)#((1->num)->A)->bool`) THEN
  ASM_CASES_TAC
   `(c:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (x0_function_field (k:A ring) N)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (x0_function_field (k:A ring) (N * l)) /\
    laurent_qexpand k l c IN ring_carrier (x0_function_field k (N * l)) /\
    (ps:(((1->num)->A)#((1->num)->A)->bool)->B) c IN ring_carrier L /\
    (sg:B->B) (ps c) = ps (laurent_qexpand k l c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_carrier (x0_function_field (k:A ring) N) SUBSET
        ring_carrier (x0_function_field k (N * l))` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `ring_homomorphism (x0_function_field (k:A ring) N,L)
         (ps:(((1->num)->A)#((1->num)->A)->bool)->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

the_interface := mg_x0moduli_tower_saved_interface;;
type_invention_error := mg_x0moduli_tower_saved_tie;;
