(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the existence of a     *)
(* place specialization with a prolongation tuple that is a model.           *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals, v a valuation ring of k0     *)
(* over q with residue map red onto k, and Ws the set of the supersingular   *)
(* places of the function field of level N over k.                           *)
(*                                                                           *)
(* X0NQ_MODEL_NAMED_GENERAL: for every level N not divisible by q there are  *)
(* a place specialization (sp,sppic) and a prolongation tuple over any       *)
(* presentation (kr,res) of the residue field that is a model and has the    *)
(* regularity law, the node value law and the order law at the fixed places, *)
(* such that the place map sp reduces divisors and has coordinates.          *)
(* X0NQ_MODEL_AT_FIBREMODEL is the same over (k,red).                        *)
(*                                                                           *)
(* X0NQ_EXISTS_PROLONG_TUPLE_MODEL, X0NQ_EXISTS_MODEL: there are a place     *)
(* specialization and a tuple with these laws.                               *)
(*                                                                           *)
(* The proofs: X_0(N) has good reduction at q, so there is a map sp of the   *)
(* places of the curve over k0 to the places of the curve over k that        *)
(* reduces divisors (X0N_PLACE_MAP_EXISTS of FLT/mg_x0n_reduction.ml);       *)
(* every such map is the place map of a place specialization                 *)
(* (X0N_PLACE_SPECIALIZATION of FLT/mg_x0n_laws.ml) and has coordinates      *)
(* (X0N_HAS_COORDINATES); the tuple exists, and its laws are                 *)
(* X0NQ_MODEL_LAWS_OF_FIBREMODEL of FLT/mg_x0model_laws.ml. The level        *)
(* one is not a case of its own: nothing here asks 1 < N.                    *)
(* ========================================================================= *)

let mg_x0model_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_laws.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0inst_charts.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_modpoly_symmetric.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
prioritize_int();; prioritize_real();; prioritize_num();;
needs "FLT/mg_x0n_reduction.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();; prioritize_num();;
needs "FLT/mg_x0n_laws.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := true;;

let mg_x0model_end_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The model with its place map named                                        *)
(* ------------------------------------------------------------------------- *)

(* The statement of X0NQ_EXISTS_PROLONG_TUPLE_MODEL below: there are a place *)
(* specialization and a prolongation tuple over any presentation (kr,res)    *)
(* of the residue field that is a model and has the regularity law, the      *)
(* node value law and the order law at the fixed places.                     *)
let x0nq_exists_prolong_tuple_model_statement =
 `!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) (kr:C ring)
    (res:B->C) Ws.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        field kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE
            res v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a
            = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k)
        ==> ?(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool))
             (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
             redbar iota w1 r1 w2 r2.
              place_specialization k k0 hq N q v m red sp sppic /\
              prolongation_tuple k k0 hq q N v red (kr,res)
                  (redbar,iota,(w1,r1),(w2,r2)) /\
              prolong_tuple_is_model k k0 hq q N v red sp kr
                  (redbar,iota,(w1,r1),(w2,r2)) /\
              prolong_tuple_regularity_law k k0 hq q N sp kr
                  (redbar,iota,(w1,r1),(w2,r2)) Ws /\
              prolong_tuple_node_value_law k k0 hq q N sp kr
                  (redbar,iota,(w1,r1),(w2,r2)) Ws /\
              prolong_tuple_order_law_fixed k k0 hq q N sp kr
                  (redbar,iota,(w1,r1),(w2,r2))`;;

(* The statement: there are a place specialization and a prolongation tuple  *)
(* over any presentation (kr,res) of the residue field that is a model and   *)
(* has the regularity law, the node value law and the order law at the fixed *)
(* places, and the place map reduces divisors and has coordinates.           *)
let x0nq_model_named_statement =
  let vs,body =
    strip_forall x0nq_exists_prolong_tuple_model_statement in
  let ant,ex = dest_imp body in
  let evs,cb = strip_exists ex in
  let two =
   `place_spec_reduces_divisors (k:A ring) (k0:B ring) (hq:real->B) N v
      (red:B->A) sp /\
    place_spec_has_coordinates k k0 hq N v red sp` in
  list_mk_forall(vs,mk_imp(ant,
    list_mk_exists(evs,list_mk_conj(conjuncts cb @ conjuncts two))));;

(* The proof: a place map that reduces divisors, its place specialization    *)
(* and its coordinates; the tuple; the laws.                                 *)
let X0NQ_MODEL_NAMED_GENERAL = prove
 (x0nq_model_named_statement,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  M4_HAVE(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    X0NQ_RESIDUE_MAP_KERNEL) THEN
  MP_TAC(SPEC_ALL X0N_PLACE_MAP_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN m4_sp_var STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL X0N_PLACE_SPECIALIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN m4_sppic_var ASSUME_TAC) THEN
  M4_HAVE(m4_at X0N_HAS_COORDINATES) THEN
  MP_TAC(m4_at X0NQ_TUPLE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  M4_HAVE(m4_at X0NQ_MODEL_LAWS_OF_FIBREMODEL) THEN
  MAP_EVERY EXISTS_TAC ([m4_sp_var; m4_sppic_var] @ m4_tup_vars) THEN
  ASM_REWRITE_TAC[]);;

(* The model with its place map named, over the residue field itself: a      *)
(* place specialization and a tuple that is a model with the three laws,     *)
(* whose place map reduces divisors and has coordinates.                     *)
let X0NQ_MODEL_AT_FIBREMODEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) Ws.
    field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\
    valuation_lies_over k0 (v,m) q /\ hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
    field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
    IMAGE red v = ring_carrier k /\
    (!a. a IN v ==> (red a = ring_0 k <=>
                     a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
    FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k)
    ==> ?(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
             ((((1->num)->A)#((1->num)->A)->bool)->bool))
         (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
         redbar iota w1 r1 w2 r2.
          place_specialization k k0 hq N q v m red sp sppic /\
          prolongation_tuple k k0 hq q N v red (k,red)
              (redbar,iota,(w1,r1),(w2,r2)) /\
          prolong_tuple_is_model k k0 hq q N v red sp k
              (redbar,iota,(w1,r1),(w2,r2)) /\
          prolong_tuple_regularity_law k k0 hq q N sp k
              (redbar,iota,(w1,r1),(w2,r2)) Ws /\
          prolong_tuple_node_value_law k k0 hq q N sp k
              (redbar,iota,(w1,r1),(w2,r2)) Ws /\
          prolong_tuple_order_law_fixed k k0 hq q N sp k
              (redbar,iota,(w1,r1),(w2,r2)) /\
          place_spec_reduces_divisors k k0 hq N v red sp /\
          place_spec_has_coordinates k k0 hq N v red sp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_char (k:A ring) = q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0; GSYM RING_OF_INT_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
    UNDISCH_TAC `ring_of_int (k0:B ring) (&q) IN m` THEN
    UNDISCH_TAC `maximal_ideal (subring_generated (k0:B ring) v) m` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraically_closed_field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; `k:A ring`; `red:B->A`]
   (INST_TYPE [`:A`,`:C`] X0NQ_MODEL_NAMED_GENERAL)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The existence of the model                                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_EXISTS_PROLONG_TUPLE_MODEL = prove
 (x0nq_exists_prolong_tuple_model_statement,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_MODEL_NAMED_GENERAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MAP_EVERY EXISTS_TAC ([m4_sp_var; m4_sppic_var] @ m4_tup_vars) THEN
  ASM_REWRITE_TAC[]);;

let X0NQ_EXISTS_MODEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) Ws.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            ~(q divides N) /\
        valuation_lies_over k0 (v,m) q /\
        hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N q
            /\
        field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=> a = ring_0 k0 \/ ~(ring_inv k0 a
            IN v))) /\
        FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k)
        ==> ?(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
            ((((1->num)->A)#((1->num)->A)->bool)->bool))
             (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
             redbar iota w1 r1 w2 r2.
              place_specialization k k0 hq N q v m red sp sppic /\
              prolongation_tuple k k0 hq q N v red (k,red)
                  (redbar,iota,(w1,r1),(w2,r2)) /\
              prolong_tuple_is_model k k0 hq q N v red sp k
                  (redbar,iota,(w1,r1),(w2,r2)) /\
              prolong_tuple_regularity_law k k0 hq q N sp k
                  (redbar,iota,(w1,r1),(w2,r2)) Ws /\
              prolong_tuple_node_value_law k k0 hq q N sp k
                  (redbar,iota,(w1,r1),(w2,r2)) Ws /\
              prolong_tuple_order_law_fixed k k0 hq q N sp k
                  (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_char (k:A ring) = q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0; GSYM RING_OF_INT_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
    UNDISCH_TAC `ring_of_int (k0:B ring) (&q) IN m` THEN
    UNDISCH_TAC `maximal_ideal (subring_generated (k0:B ring) v) m` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraically_closed_field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; `k:A ring`; `red:B->A`]
   (INST_TYPE [`:A`,`:C`] X0NQ_EXISTS_PROLONG_TUPLE_MODEL)) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_x0model_end_saved_interface;;
type_invention_error := mg_x0model_end_saved_tie;;
