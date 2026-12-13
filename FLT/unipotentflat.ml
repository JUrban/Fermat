(* ========================================================================= *)
(* The unipotent case of the flat tangent bound, and the flat tangent bound  *)
(* at a place of an algebraic closure of Q.                                  *)
(*                                                                           *)
(* PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND: on the p-adic side, p odd,    *)
(* for a plane V over a finite field k of characteristic p with a discrete   *)
(* action of the Galois group whose determinant is the cyclotomic character  *)
(* and which is the module of points of a finite flat group scheme over Z_p  *)
(* with local Cartier dual, the classes of the continuous crossed            *)
(* homomorphisms into ad V with a flat tangent lift lie in a finite          *)
(* submodule of the first cohomology of dimension at most h^0 + 1. It is the *)
(* count of the cocycles of Kummer level p^2 - 2 over the tame field         *)
(* (FLT/flat_unipotent_count.ml: a bound of Fontaine's kind for the          *)
(* ramification of the Kummer elements of a flat cocycle, and a count along  *)
(* the unit filtration of the tame field).                                   *)
(*                                                                           *)
(* FLAT_TANGENT_BOUND_QBAR: the flat tangent bound of                        *)
(* FLT/twpresentationflat.ml at a place over an odd prime p, for a flat      *)
(* representation with the cyclotomic determinant on the decomposition       *)
(* group: the assembly of the unipotent case with the lemmas of              *)
(* FLT/flattangent.ml.                                                       *)
(* ========================================================================= *)

needs "FLT/flatext.ml";;
needs "FLT/raynaud.ml";;
needs "Algebra/flatness.ml";;
needs "Library/iter_lemmas.ml";;
needs "FLT/powsubst.ml";;
needs "Algebra/cohenmacaulay.ml";;
needs "FLT/flat_unipotent_count.ml";;

(* ------------------------------------------------------------------------- *)
(* The unipotent case.                                                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND = prove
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
  MATCH_ACCEPT_TAC PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND_DET);;

(* ------------------------------------------------------------------------- *)
(* The assembly. PADIC_FLAT_TANGENT_CLASSES_BOUND is the bound for ad on the *)
(* p-adic side: by FLAT_GALOIS_MODULE_PADIC_CASES_2, V has a unipotent model *)
(* (PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND applies), a connected model   *)
(* (FLAT_GALOIS_MODULE_PADIC_CONNECTED_DUAL_2 turns it into a unipotent one) *)
(* or an ordinary line (PADIC_ORDINARY_FLAT_TANGENT_CLASSES_BOUND).          *)
(* PADIC_FLAT_TRACE_ZERO_CLASSES_BOUND adds the scalar class of A6 and takes *)
(* the preimage in H^1(G,ad^0); the trace-zero condition cocycles of         *)
(* flatlocal.ml are continuous, and their tangent lifts are flat, so their   *)
(* classes lie in it. FLAT_TANGENT_BOUND_QBAR moves this to a place of qb    *)
(* over p (A7): it is H7 for p odd under A5-det, with the hypotheses of      *)
(* twpresentationflat.ml's FLAT_LOCAL_CONDITION_QBAR plus qb algebraically   *)
(* closed, p odd and ring_char k = p.                                        *)
(* ------------------------------------------------------------------------- *)

let PADIC_FLAT_TANGENT_CLASSES_BOUND = prove
 (`!p (c:C ring) h g (k:K ring) act t0 n0.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (FST(free_module k {i:num | i < 2})) act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_det k (free_module k {i:num | i < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        t0 IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t0 y) y) < &1) /\
        (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
             ==> t0 y = ring_pow c y n0) /\
        ~((n0 == 1) (mod p))
        ==> ?Lt. submodule k
                   (group_continuous_cohomology
                      (galois_group(padic_number_field p,c) h)
                      (krull_topology(padic_number_field p,c) h)
                      (hom_module k (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))
                      (hom_module_action
                         (galois_group(padic_number_field p,c) h)
                         (free_module k {i:num | i < 2}) act act) 1) Lt /\
                 FINITE Lt /\
                 module_dimension k
                  (subgroup_generated
                     (FST(group_continuous_cohomology
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {i:num | i < 2},
                                      free_module k {i | i < 2}))
                        (hom_module_action
                           (galois_group(padic_number_field p,c) h)
                           (free_module k {i:num | i < 2}) act act) 1)) Lt,
                   SND(group_continuous_cohomology
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {i:num | i < 2},
                                      free_module k {i | i < 2}))
                        (hom_module_action
                           (galois_group(padic_number_field p,c) h)
                           (free_module k {i:num | i < 2}) act act) 1)) <=
                 module_dimension k
                  (group_continuous_cohomology
                     (galois_group(padic_number_field p,c) h)
                     (krull_topology(padic_number_field p,c) h)
                     (hom_module k (free_module k {i:num | i < 2},
                                   free_module k {i | i < 2}))
                     (hom_module_action
                        (galois_group(padic_number_field p,c) h)
                        (free_module k {i:num | i < 2}) act act) 0)
                 + 1 /\
                 {right_coset
                    (subgroup_generated
                      (FST(group_cochains
                         (galois_group(padic_number_field p,c) h)
                         (hom_module k (free_module k {i:num | i < 2},
                                       free_module k {i | i < 2})) 1))
                      (group_continuous_cocycles
                         (galois_group(padic_number_field p,c) h)
                         (krull_topology(padic_number_field p,c) h)
                         (hom_module k (free_module k {i:num | i < 2},
                                       free_module k {i | i < 2}))
                         (hom_module_action
                            (galois_group(padic_number_field p,c) h)
                            (free_module k {i:num | i < 2}) act act) 1))
                    (group_continuous_coboundaries
                       (galois_group(padic_number_field p,c) h)
                       (krull_topology(padic_number_field p,c) h)
                       (hom_module k (free_module k {i:num | i < 2},
                                     free_module k {i | i < 2}))
                       (hom_module_action
                          (galois_group(padic_number_field p,c) h)
                          (free_module k {i:num | i < 2}) act act) 1)
                    (RESTRICTION
                       (group_tuples
                          (galois_group(padic_number_field p,c) h) 1)
                       (\t. z(t 0))) | z |
                  z IN continuous_crossed_homomorphisms
                         (galois_group(padic_number_field p,c) h)
                         (krull_topology(padic_number_field p,c) h)
                         (hom_module k (free_module k {i:num | i < 2},
                                       free_module k {i | i < 2}))
                         (hom_module_action
                            (galois_group(padic_number_field p,c) h)
                            (free_module k {i:num | i < 2}) act act) /\
                  flat_galois_module (padic_integer_ring p,c)
                    (h o padic_integer_inclusion p)
                    (FST(free_module (dual_numbers_ring k)
                                     {i:num | i < 2}))
                    (tangent_lift 2 k act z)} SUBSET Lt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LABEL_TAC "U" PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  REWRITE_TAC[group_module] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
                 `t0:C->C`; `n0:num`]
    FLAT_GALOIS_MODULE_PADIC_CASES_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [REMOVE_THEN "U" (MP_TAC o SPECL
     [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`]) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `k:K ring`; `act:(C->C)->(num->K)->num->K`]
      FLAT_GALOIS_MODULE_PADIC_CONNECTED_DUAL_2) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPECL
     [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`]) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
                   `u:num->K`; `t0:C->C`; `n0:num`]
      PADIC_ORDINARY_FLAT_TANGENT_CLASSES_BOUND) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_FLAT_TRACE_ZERO_CLASSES_BOUND = prove
 (`!p (c:C ring) h g (k:K ring) act (l:L ring) (pl:L->K) t0 n0.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {i:num | i < 2}) act /\
        residue_map (l,k) pl /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (FST(free_module k {i:num | i < 2})) act /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_det k (free_module k {i:num | i < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        t0 IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t0 y) y) < &1) /\
        (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
             ==> t0 y = ring_pow c y n0) /\
        ~((n0 == 1) (mod p))
        ==> ?Lt. submodule k
                (group_continuous_cohomology
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action (galois_group(padic_number_field p,c) h)
                     (free_module k {i | i < 2}) act act) 1) Lt /\
              module_dimension k
                (subgroup_generated
                  (FST(group_continuous_cohomology
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {i | i < 2}) act act) 1)) Lt,
                 SND(group_continuous_cohomology
                   (galois_group(padic_number_field p,c) h)
                   (krull_topology(padic_number_field p,c) h)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (galois_group(padic_number_field p,c) h)
                      (free_module k {i | i < 2}) act act) 1)) <=
              module_dimension k
                (group_continuous_cohomology
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action (galois_group(padic_number_field p,c) h)
                     (free_module k {i | i < 2}) act act) 0) + 1 /\
              {right_coset
                (subgroup_generated
                  (FST(group_cochains (galois_group(padic_number_field p,c) h)
                    (trace_zero_module k (free_module k {i | i < 2})) 1))
                  (group_continuous_cocycles
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {i | i < 2}) act act) 1))
                (group_continuous_coboundaries
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action (galois_group(padic_number_field p,c) h)
                     (free_module k {i | i < 2}) act act) 1)
                (RESTRICTION
                  (group_tuples (galois_group(padic_number_field p,c) h) 1)
                  (\t. z(t 0))) | z |
               z IN {d | d IN condition_cocycles
                               (galois_group(padic_number_field p,c) h) 2 k
                               act pl
                               (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                                 (rho:(C->C)->(num->K#K)->num->K#K).
                                  flat_condition (padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p) 2 x rho /\
                                  kernel_condition
                                    (galois_group(padic_number_field p,c) h) 2
                                    {w | w subgroup_of
                                         galois_group
                                           (padic_number_field p,c) h /\
                                         open_in
                                          (krull_topology
                                            (padic_number_field p,c) h) w}
                                    x rho) /\
                         !g. g IN group_carrier
                                   (galois_group(padic_number_field p,c) h)
                             ==> module_trace k (free_module k {i | i < 2})
                                   (d g) = ring_0 k}}
              SUBSET Lt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  REWRITE_TAC[group_module] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    REWRITE_TAC[galois_extension] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p))
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c ((h o padic_integer_inclusion p) b) y =
                  (h o padic_integer_inclusion p) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `krull_topology(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    krull_topology(padic_number_field p,c) h`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[krull_topology]; ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,c:C ring)
                      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides 2) /\ ~(ring_char(k:K ring) divides 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `2`; `k:K ring`; `act:(C->C)->(num->K)->num->K`]
   TRACE_ZERO_ADJOINT_FREE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[profinite_group]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
                 `t0:C->C`; `n0:num`]
    PADIC_FLAT_TANGENT_CLASSES_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `Lt:(((num->C->C)->(num->K)->num->K)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:K ring`; `2`; `act:(C->C)->(num->K)->num->K`]
    FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:(C->C)->K` (CONJUNCTS_THEN ASSUME_TAC))] THEN
  MP_TAC(ISPECL
   [`galois_group(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `2`; `k:K ring`; `act:(C->C)->(num->K)->num->K`; `a:(C->C)->K`]
   TRACE_ZERO_COHOMOLOGY_1_SCALAR_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM((fun th ->
    MP_TAC(ISPECL
     [`galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `2`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
      `Lt:(((num->C->C)->(num->K)->num->K)->bool)->bool`;
      rand(rator(dest_neg(concl th)))]
     TRACE_ZERO_COHOMOLOGY_1_PREIMAGE_BOUND)) o
    check (fun th -> is_neg(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_continuous_cohomology_map"))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_GSPEC] o
      check (fun th -> can (term_match []
        `s SUBSET (Lt:(((num->C->C)->(num->K)->num->K)->bool)->bool)`)
        (concl th))) THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
      `Lt0:(((num->C->C)->(num->K)->num->K)->bool)->bool`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `Lt0:(((num->C->C)->(num->K)->num->K)->bool)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  X_GEN_TAC `d:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=)
      `Lt0:(((num->C->C)->(num->K)->num->K)->bool)->bool`)) (concl th))) THEN
  SUBGOAL_THEN
   `(d:(C->C)->(num->K)->num->K) IN continuous_crossed_homomorphisms
      (galois_group(padic_number_field p,c) h)
      (krull_topology(padic_number_field p,c) h)
      (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {i:num | i < 2}) act act)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p`;
                   `2`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
                   `l:L ring`; `pl:L->K`] FLAT_CONDITION_COCYCLES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `galois_group(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `hom_module k (free_module (k:K ring) {i:num | i < 2},
                   free_module k {i | i < 2})`;
    `hom_module_action (galois_group(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {i:num | i < 2})
       (act:(C->C)->(num->K)->num->K) act`;
    `d:(C->C)->(num->K)->num->K`]
   CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[discrete_group_module]; ASM_SMT_TAC[profinite_group]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples (galois_group(padic_number_field p,c:C ring)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1)
      (\t. (d:(C->C)->(num->K)->num->K)(t 0)) IN
    group_continuous_cocycles (galois_group(padic_number_field p,c) h)
      (krull_topology(padic_number_field p,c) h)
      (trace_zero_module k (free_module (k:K ring) {i:num | i < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {i:num | i < 2}) (act:(C->C)->(num->K)->num->K) act)
      1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `2`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
      `RESTRICTION (group_tuples (galois_group(padic_number_field p,c:C ring)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1)
         (\t. (d:(C->C)->(num->K)->num->K)(t 0))`]
     GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; group_tuples; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `trace_zero_module k (free_module (k:K ring) {i:num | i < 2})`;
      `hom_module_action (galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {i:num | i < 2})
         (act:(C->C)->(num->K)->num->K) act`; `1`]
     CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `RESTRICTION (group_tuples (galois_group(padic_number_field p,c:C ring)
                    (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1)
        (\t. (d:(C->C)->(num->K)->num->K)(t 0))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `2`; `k:K ring`; `act:(C->C)->(num->K)->num->K`;
    `RESTRICTION (group_tuples (galois_group(padic_number_field p,c:C ring)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1)
       (\t. (d:(C->C)->(num->K)->num->K)(t 0))`]
   TRACE_ZERO_COHOMOLOGY_1_MAP_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_GSPEC] o
    check (fun th -> can (term_match []
      `s SUBSET (Lt:(((num->C->C)->(num->K)->num->K)->bool)->bool)`)
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    is_comb c && is_comb(rator c) &&
    (try fst(dest_const(rator(rator c))) = "IN" &&
         fst(dest_const(fst(strip_comb(rand c)))) = "condition_cocycles" &&
         type_of(lhand c) = `:(C->C)->(num->K)->num->K`
     with Failure _ -> false))) THEN
  REWRITE_TAC[condition_cocycles; IN_ELIM_THM; flat_condition] THEN
  SIMP_TAC[]);;

let FLAT_TANGENT_BOUND_QBAR = prove
 (`!(qb:A ring) p v m (k:K ring) (Gv:(A->A)group) topv rb (l:L ring)
    (pl:L->K).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over qb (v,m) p /\
        Gv = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topv = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gv) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        flat_galois_module
          (subring_generated qb
           (v INTER fixed_field qb (group_carrier Gv)),qb) I
          (FST(free_module k {i | i < 2})) rb /\
        (!g. g IN group_carrier Gv
             ==> module_det k (free_module k {i:num | i < 2}) (rb g) =
                 ring_of_int k (cyclotomic_character qb p g))
        ==> flat_tangent_bound qb (v,m) k rb pl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `topv:(A->A)topology`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Gv:(A->A)group`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over] o
    check (fun th -> can (term_match []
      `valuation_lies_over (qb:A ring) (v,m) p`) (concl th))) THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    PADIC_EMBEDDING_OVER_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) /\
    field_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,
                 c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
      (h o padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `qb:A ring`; `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `m:A->bool` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `qb:A ring`; `e:A->((num->int->bool)#(num->int->bool)->bool)#num`;
    `m:A->bool`; `k:K ring`; `rb:(A->A)->(num->K)->num->K`]
   PADIC_DECOMPOSITION_DET_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `qb:A ring`; `e:A->((num->int->bool)#(num->int->bool)->bool)#num`;
    `m:A->bool`; `FST(free_module (k:K ring) {i:num | i < 2})`;
    `rb:(A->A)->(num->K)->num->K`]
   FLAT_GALOIS_MODULE_PADIC_OF_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `g:((num->int->bool)#(num->int->bool)->bool)#num->real`;
    `qb:A ring`; `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   PADIC_INERTIA_ROOTS_OF_UNITY_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `qb:A ring`; `e:A->((num->int->bool)#(num->int->bool)->bool)#num`;
    `m:A->bool`]
   LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`;
    `decomposition_group(subfield_generated qb {},qb) I
       (m INTER ring_carrier(ring_of_integers (qb:A ring)))`;
    `subtopology (krull_topology(subfield_generated qb {},qb) I)
       (group_carrier(decomposition_group(subfield_generated qb {},
                                          qb) I
          (m INTER ring_carrier(ring_of_integers (qb:A ring)))))`;
    `galois_group(padic_number_field p,
                  c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) h`;
    `krull_topology(padic_number_field p,
                    c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) h`;
    `free_module (k:K ring) {i:num | i < 2}`; `rb:(A->A)->(num->K)->num->K`;
    `local_galois_to_global
       (qb:A ring,c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) e`]
   DISCRETE_GROUP_MODULE_PULLBACK) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_isomorphism; group_isomorphisms];
      ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `~((2 == 1) (mod p)) /\ ~(ring_char(k:K ring) divides 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN REWRITE_TAC[CONG] THEN
    SUBGOAL_THEN `2 < p` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 < p ==> 1 < p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `k:K ring`;
    `rb:(A->A)->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
    `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   FLAT_TANGENT_BOUND_OF_PADIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `g:((num->int->bool)#(num->int->bool)->bool)#num->real`; `k:K ring`;
    `\x. (rb:(A->A)->(num->K)->num->K)
           (local_galois_to_global
             (qb:A ring,
              c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) e x)`;
    `l:L ring`; `pl:L->K`;
    `t0:(((num->int->bool)#(num->int->bool)->bool)#num)->
        ((num->int->bool)#(num->int->bool)->bool)#num`; `2`]
   PADIC_FLAT_TRACE_ZERO_CLASSES_BOUND) THEN
  ASM_REWRITE_TAC[]);;
