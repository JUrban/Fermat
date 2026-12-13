(* ========================================================================= *)
(* Lemmas for the localization of the global bridge data at a finite place.  *)
(* For a finite Galois level L inside Q_S of an algebraic closure k of Q, an *)
(* algebraic closure c of Q_q with (q) in S and an embedding j : k -> c, the *)
(* units of the completion of L at the prime Q of j are the units of the     *)
(* local field e of FLT/gslocalbridge.ml, and at a place of k the            *)
(* restriction to the decomposition group vanishes iff the local pullback is *)
(* a continuous coboundary.                                                  *)
(*                                                                           *)
(* Plan of the file:                                                         *)
(*  1. The local-to-global maps of H = Gal(c/Q_q): local_galois_to_global    *)
(*     is continuous; prl is its restriction to L, and its restriction iv to *)
(*     Q_S is a continuous homomorphism into G_S.                            *)
(*  2. The completion of L at Q against e: D_Q = prl(H) and a                *)
(*     D_Q-isomorphism of the units of the completion onto e^x extending j.  *)
(*  3. The places bridge.                                                    *)
(*  4. The global inputs: the place restrictions, the twisted dual as a      *)
(*     discrete G_S-module and the G_S-equivariance of the mu_p pairing      *)
(*     (MUEQ).                                                               *)
(*  5. The local package: in the Sha setting, at every place of W the local  *)
(*     H^i (i <= 2) of M and of its twisted dual are finite, the local Euler *)
(*     characteristic of M is 0 at q <> p and -dim M at p, and H^i of the    *)
(*     real place vanishes for i <> 0 (p odd).                               *)
(*                                                                           *)
(* Needs: FLT/brauer_reciprocity.ml (the completion embedding                *)
(* PADIC_EMBEDDING_NUMBER_FIELD_PLACE and                                    *)
(* NUMBER_FIELD_COMPLETION_EMBEDDING_EXISTS/_IMAGE),                         *)
(* ANT/unramified_outside.ml (maximal_unramified_outside), ANT/sunits.ml     *)
(* (s_unit_group) and FLT/localfield_eulerp.ml (CFT_LOCAL_EULER_P, for       *)
(* section 5).                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 10 theorems of this file are kept.   *)

needs "FLT/contcohomology.ml";;
needs "Library/pidmodules.ml";;
needs "FLT/gstatenakayama.ml";;
needs "FLT/kummer.ml";;
needs "FLT/localfield_l2g.ml";;
needs "FLT/localfield_brauerunr.ml";;
needs "Library/representations.ml";;
needs "FLT/brauer_reciprocity.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/sunits.ml";;
needs "FLT/localfield_eulerp.ml";;

(* ========================================================================= *)
(* 3. The places bridge.                                                     *)
(* ========================================================================= *)

(* Local data c, hq, j inducing a valuation of k over q exist, at the type   *)
(* of the place data of GALOIS_GROUP_UNRAMIFIED_OUTSIDE_POITOU_TATE_TAIL of  *)
(* FLT/gstail.ml (ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH and                     *)
(* QBAR_PADIC_EMBEDDING_PLACE_EXISTS of FLT/gslocal.ml).                     *)

let VALUATION_LIES_OVER_PADIC_EMBEDDING_EXISTS = prove
 (`!(k:A ring) q (V:A->bool) (Mv:A->bool).
     ring_char k = 0 /\ algebraically_closed_field k /\
     galois_extension(subfield_generated k {},k) I /\
     prime q /\ valuation_lies_over k (V,Mv) q
     ==> ?(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) hq j.
           algebraic_extension(padic_number_field q,c) hq /\
           algebraically_closed_field c /\ ring_monomorphism(k,c) j /\
           {x | x IN ring_carrier k /\
                integral_element (padic_integer_ring q,c)
                  (hq o padic_integer_inclusion q) (j x)} = V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `valuation_lies_over (k:A ring) (V,Mv) q` THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(padic_number_field q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
     `hq:((num->int->bool)#(num->int->bool)->bool)->
         ((num->int->bool)#(num->int->bool)->bool)#num`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `V:A->bool`; `Mv:A->bool`;
    `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `hq:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`]
    QBAR_PADIC_EMBEDDING_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `j:A->((num->int->bool)#(num->int->bool)->bool)#num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `hq:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`;
    `j:A->((num->int->bool)#(num->int->bool)->bool)#num`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 4. The global inputs.                                                     *)
(* ========================================================================= *)

(* Under the place hypotheses each Gv v is profinite and the restriction iv  *)
(* v to Q_S is a continuous homomorphism Gv v -> G_S: the restriction G_Q -> *)
(* G_S is (GALOIS_GROUP_RESTRICTION_HOMOMORPHISM and                         *)
(* CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION); the real place   *)
(* <ccj> has order 2 and the discrete topology; a finite place by            *)
(* QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP.                              *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_PLACE_RESTRICTIONS = prove
 (`!(qb:A ring) (W:num->bool) SI (V:num->A->bool) (Mv:num->A->bool) ccj
   (Gv:num->(A->A)group) (topv:num->(A->A)topology) (iv:num->(A->A)->A->A).
     ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     FINITE W /\ (!q. q IN W ==> q = 0 \/ prime q) /\
     (!P. P IN SI <=>
          ?q. q IN W /\ ~(q = 0) /\
              P = ideal_generated
                    (ring_of_integers(subfield_generated qb {}))
                    {ring_of_num qb q}) /\
     (!q. q IN W /\ ~(q = 0)
          ==> valuation_lies_over qb (V q,Mv q) q /\
              Gv q = decomposition_group
                       (subfield_generated qb {},qb) I
                       (Mv q INTER ring_carrier(ring_of_integers qb)) /\
              topv q = subtopology
                        (krull_topology
                          (subfield_generated qb {},qb) I)
                        (group_carrier(Gv q))) /\
     (!v. iv v = (\f x. if x IN maximal_unramified_outside
                                  (subfield_generated qb {},qb)
                                  I SI
                        then f x else x)) /\
     ccj IN group_carrier(galois_group(subfield_generated qb {},qb)
                           I) /\
     group_mul (galois_group(subfield_generated qb {},qb) I) ccj ccj =
     group_id (galois_group(subfield_generated qb {},qb) I) /\
     ~(ccj = group_id(galois_group(subfield_generated qb {},qb) I)) /\
     Gv 0 = subgroup_generated
             (galois_group(subfield_generated qb {},qb) I) {ccj} /\
     topv 0 = discrete_topology(group_carrier(Gv 0))
     ==> !v. v IN W
             ==> profinite_group (Gv v) (topv v) /\
                 group_homomorphism
                  (Gv v,
                   galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
                  (iv v) /\
                 continuous_map
                  (topv v,
                   krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
                  (iv v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated qb {}) /\
    field_extension(subfield_generated qb {},qb) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
                 `SI:(A->bool)->bool`] MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
                 `SI:(A->bool)->bool`] GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  (* The restriction R to Q_S is a continuous homomorphism G_Q -> G_S.    *)
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated qb {},qb) I,
      galois_group(subfield_generated qb {},
        subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I)
     (\f x. if x IN maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI
            then (f:A->A) x else x) /\
    continuous_map
     (krull_topology(subfield_generated qb {},qb) I,
      krull_topology(subfield_generated qb {},
        subfield_generated qb (maximal_unramified_outside
          (subfield_generated qb {},qb) I SI)) I)
     (\f x. if x IN maximal_unramified_outside
                     (subfield_generated qb {},qb) I SI
            then (f:A->A) x else x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "RH") (LABEL_TAC "RC")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`;
                     `qb:A ring`;
                     `maximal_unramified_outside
                       (subfield_generated qb {},qb) (I:A->A) SI`]
        GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[IMAGE_I; GALOIS_IMP_NORMAL_EXTENSION];
      MATCH_MP_TAC CONTINUOUS_MAP_KRULL_TOPOLOGY_INTERMEDIATE_RESTRICTION THEN
      ASM_SIMP_TAC[IMAGE_I; GALOIS_IMP_NORMAL_EXTENSION]];
    ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_forall(concl th) &&
    (let v,b = dest_forall(concl th) in is_eq b &&
     is_comb(lhs b) && rand(lhs b) = v &&
     is_var(rator(lhs b)) && fst(dest_var(rator(lhs b))) = "iv"))) THEN
  ASM_CASES_TAC `v = 0` THENL
   [(* The real place: Gv 0 = <ccj> of order 2, discrete.                 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `FINITE(group_carrier(subgroup_generated
        (galois_group(subfield_generated qb {},qb) I) {ccj:A->A}))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_element_order
         (galois_group(subfield_generated qb {},qb) I) (ccj:A->A) =
        2`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`galois_group(subfield_generated qb {},qb)
                          (I:A->A)`; `ccj:A->A`] GROUP_ELEMENT_ORDER_EQ_2) THEN
        ASM_SIMP_TAC[GROUP_POW_2];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`galois_group(subfield_generated qb {},qb)
                        (I:A->A)`; `ccj:A->A`]
        FINITE_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PROFINITE_GROUP_FINITE_DISCRETE;
                 CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY] THEN
    USE_THEN "RH" (fun th -> REWRITE_TAC[MATCH_MP
      GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED th]) THEN
    REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (\f x. if x IN maximal_unramified_outside
                            (subfield_generated qb {},qb) I SI
                   then (f:A->A) x else x)
            (group_carrier(galois_group(subfield_generated qb {},qb)
               I))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN
      REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      USE_THEN "RH" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism])];
    ALL_TAC] THEN
  (* A finite place q: Gv q is the decomposition group of (V q,Mv q).      *)
  SUBGOAL_THEN `prime v` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "valuation_lies_over")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `v:num`; `(V:num->A->bool) v`;
                 `(Mv:num->A->bool) v`; `(Gv:num->(A->A)group) v`;
                 `(topv:num->(A->A)topology) v`]
    QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[decomposition_group] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    USE_THEN "RH" ACCEPT_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    USE_THEN "RC" ACCEPT_TAC]);;

(* The dual of a finite discrete G_S-module over a field of                  *)
(* characteristic p, twisted by the mod-p cyclotomic character, is a         *)
(* discrete G_S-module (DISCRETE_GROUP_MODULE_DUAL_TWIST with gsbase's       *)
(* GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER).                    *)

let GALOIS_GROUP_UNRAMIFIED_OUTSIDE_DISCRETE_DUAL_TWIST = prove
 (`!p (qb:A ring) (SI:(A->bool)->bool) (r:K ring) (M:X group#(K->X->X)) act.
     prime p /\ ring_char qb = 0 /\ algebraically_closed_field qb /\
     galois_extension(subfield_generated qb {},qb) I /\
     ideal_generated (ring_of_integers(subfield_generated qb {}))
                     {ring_of_num qb p} IN SI /\
     field r /\ ring_char r = p /\
     discrete_group_module r
       (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
       (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I) M act /\
     FINITE(group_carrier(FST M))
     ==> discrete_group_module r
          (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          (krull_topology(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
          (dual_module r M)
          (hom_module_action
            (galois_group(subfield_generated qb {},
          subfield_generated qb (maximal_unramified_outside
            (subfield_generated qb {},qb) I SI)) I)
            M act
            (\g a. ring_mul r (ring_of_int r (cyclotomic_character qb p g))
             a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:K ring`;
    `galois_group(subfield_generated qb {},
       subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I SI)) (I:A->A)`;
    `krull_topology(subfield_generated qb {},
       subfield_generated qb (maximal_unramified_outside
         (subfield_generated qb {},qb) I SI)) (I:A->A)`;
    `M:X group#(K->X->X)`; `act:(A->A)->X->X`;
    `\g:A->A. ring_of_int (r:K ring) (cyclotomic_character (qb:A ring) p g)`]
    DISCRETE_GROUP_MODULE_DUAL_TWIST) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `SI:(A->bool)->bool`; `p:num`; `r:K ring`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY]);;
